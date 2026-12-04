#!/usr/bin/env python3
"""Run the Risp Draft 0.9 LF trial. Requires Python 3.9+ and its standard library.

Implements the proof forms of §23. The executable host for the trial accepts
unary U32 definitions with scalar expressions, local scalar bindings, assignment,
drop and direct calls. Replay of a block charges each statement at the same depth.
It also accepts one-stage exports consisting of a single such code template.
Use --demo beside return-proof.risp to see accepted and rejected edits.
"""

import argparse
import re
import sys
from pathlib import Path


class TrialError(Exception):
    pass


class ReadError(TrialError):
    pass


class FrontError(TrialError):
    pass


class StaticError(TrialError):
    pass


class OutsideTrial(TrialError):
    pass


WORD_MAX = 2**32 - 1
ID = re.compile(r"[A-Za-z_][A-Za-z0-9_-]*\Z")
EXTRA_IDS = {"bool->datum", "u32->datum", "symbol->datum"}
CORE_WORDS = set("""def view Unit Bool U32 Symbol Datum Copy Pair Fn
    mut ref ref-mut project field if begin let let-mut borrow assign-root replace-place write-ref
    touch drop shared unique via share reborrow unit symbol quote pair cons add
    is-zero symbol-equal bool->datum u32->datum symbol->datum lambda invoke load fn-val inst
    match-datum match-ref nil bool num sym""".split())
STAGE_WORDS = set("staged base emit Code code splice lift glet fold-u32".split())
LF_WORDS = set("""lf family rule theorem type Pi lam app the
    core by-run Word WordFn Returns""".split())


def identifier(x):
    return isinstance(x, str) and (ID.fullmatch(x) or x in EXTRA_IDS)


def number(x):
    if not isinstance(x, str) or not x.isascii() or not x.isdigit():
        raise FrontError(f"expected a word numeral, found {x!r}")
    digits = x.lstrip("0") or "0"
    if len(digits) > 10 or int(digits) > WORD_MAX:
        raise ReadError("numeral exceeds U32")
    return int(digits)


def read(source):
    if not source.isascii():
        raise ReadError("Risp source must be ASCII")
    stack = [[]]
    for token in re.findall(r";[^\n]*|[()]|[^(); \t\r\n]+", source):
        if token.startswith(";"):
            continue
        if token == "(":
            stack.append([])
        elif token == ")":
            if len(stack) == 1:
                raise ReadError("unexpected closing parenthesis")
            stack[-2].append(stack.pop())
        else:
            if token.isdigit():
                number(token)
            elif not identifier(token) and token not in ("#t", "#f"):
                raise ReadError(f"invalid token {token!r}")
            stack[-1].append(token)
    if len(stack) != 1:
        raise ReadError("missing closing parenthesis")
    return stack[0]


def form(x, head, count):
    return isinstance(x, list) and len(x) == count + 1 and x[0] == head


def binder(x):
    if not isinstance(x, list) or len(x) != 2 or not identifier(x[0]) or x[0] in LF_WORDS:
        raise FrontError(f"expected an LF binder, found {x!r}")
    return x[0], x[1]


class WordModule:
    def __init__(self, items):
        self.defs = {}
        self.public = set()
        self.staged = len(items) == 1 and isinstance(items[0], list) and items[0][:1] == ["staged"]
        if self.staged:
            module = items[0]
            if (len(module) < 4 or module[1] != "1" or
                    not isinstance(module[2], list) or module[2][:1] != ["base"]):
                raise OutsideTrial("supported staged host: one build phase and simple U32 templates")
            for item in module[2][1:]:
                self.definition(item)
            for idx, export in enumerate(module[3:]):
                if not form(export, "emit", 4) or export[2:4] != [["U32"], "U32"]:
                    raise OutsideTrial("expected a unary U32 export")
                _, name, _, _, template = export
                if not form(template, "code", 3):
                    raise OutsideTrial("this host builds a literal code template")
                helper = f"@package-{idx}"
                self.definition(["def", helper, [], *template[1:]], private=True)
                self.add(name, "arg", [helper, "arg"], private=False)
        else:
            for item in items:
                self.definition(item)
        for param, body in self.defs.values():
            self.validate_expr(body, param)

    def definition(self, item, private=False):
        if not form(item, "def", 5) or item[2] != [] or item[4] != "U32":
            raise OutsideTrial("the executable host accepts monomorphic unary U32 functions")
        params = item[3]
        if (not isinstance(params, list) or len(params) != 1 or
                not isinstance(params[0], list) or len(params[0]) != 2 or params[0][1] != "U32"):
            raise OutsideTrial("expected one owned U32 parameter")
        self.add(item[1], params[0][0], item[5], private)

    def add(self, name, param, body, private):
        if (not private and not identifier(name)) or not identifier(param) or name in self.defs:
            raise FrontError("malformed or duplicate executable definition")
        reserved = CORE_WORDS | STAGE_WORDS if self.staged else CORE_WORDS
        if name in reserved or param in reserved:
            raise OutsideTrial("the trial accepts ordinary, unreserved executable binder names")
        self.defs[name] = (param, body)
        if not private:
            self.public.add(name)

    def validate_expr(self, e, param):
        scope = {param: ("U32", False)}
        if self.expression_type(e, scope) != "U32":
            raise StaticError("a trial function must return U32")

    def expression_type(self, e, scope):
        if isinstance(e, str):
            if e.isdigit():
                return "U32"
            if e in ("#t", "#f"):
                return "Bool"
            if e in scope:
                return scope[e][0]
            raise FrontError(f"unbound executable name {e!r}")
        if form(e, "unit", 0):
            return "Unit"
        if form(e, "add", 2) or form(e, "is-zero", 1):
            for operand in e[1:]:
                if self.expression_type(operand, scope) != "U32":
                    raise StaticError(f"{e[0]} expects word operands")
            return "U32" if e[0] == "add" else "Bool"
        if form(e, "if", 3):
            if self.expression_type(e[1], scope) != "Bool":
                raise StaticError("if expects a boolean condition")
            ty = self.expression_type(e[2], scope)
            if self.expression_type(e[3], scope) != ty:
                raise StaticError("if branches have different types")
            return ty
        if isinstance(e, list) and e[:1] == ["begin"]:
            if len(e) < 2:
                raise FrontError("begin requires a result expression")
            local = dict(scope)
            for stmt in e[1:-1]:
                self.check_statement(stmt, local)
            return self.expression_type(e[-1], local)
        if isinstance(e, list) and len(e) == 2 and isinstance(e[0], str) and e[0] in self.defs:
            if self.expression_type(e[1], scope) != "U32":
                raise StaticError("a trial call expects a U32 argument")
            return "U32"
        raise OutsideTrial(f"outside the trial's scalar expression grammar: {e!r}")

    def check_statement(self, stmt, scope):
        if form(stmt, "drop", 1):
            self.expression_type(stmt[1], scope)
            return
        if form(stmt, "let", 3) or form(stmt, "let-mut", 3):
            op, name, ty, rhs = stmt
            reserved = CORE_WORDS | STAGE_WORDS if self.staged else CORE_WORDS
            if not identifier(name) or name in reserved:
                raise FrontError("invalid local binding name")
            if ty not in ("U32", "Bool", "Unit"):
                raise OutsideTrial("trial locals have scalar word, boolean or unit type")
            if self.expression_type(rhs, scope) != ty:
                raise StaticError("initializer type differs from local annotation")
            scope[name] = (ty, op == "let-mut")
            return
        if form(stmt, "assign-root", 2):
            _, name, rhs = stmt
            if not identifier(name) or name not in scope:
                raise FrontError("invalid or unresolved assignment root")
            ty, mutable = scope[name]
            if self.expression_type(rhs, scope) != ty or not mutable:
                raise StaticError("assignment requires a mutable root of the operand type")
            return
        raise OutsideTrial(f"outside the trial's scalar statement grammar: {stmt!r}")

    def replay(self, name, argument, fuel):
        def child_bound(remaining):
            if remaining == 0:
                raise StaticError("the written by-run bound was exhausted")
            return remaining - 1

        def statement(stmt, env, remaining):
            child = child_bound(remaining)
            op = stmt[0]
            if op == "drop":
                evaluate(stmt[1], env, child)
            elif op in ("let", "let-mut"):
                env[stmt[1]] = [evaluate(stmt[3], env, child)]
            else:  # assign-root, validated before replay
                value = evaluate(stmt[2], env, child)
                env[stmt[1]][0] = value

        def evaluate(e, env, remaining):
            child = child_bound(remaining)
            if isinstance(e, str):
                if e.isdigit():
                    return number(e)
                if e in ("#t", "#f"):
                    return e == "#t"
                return env[e][0]
            op = e[0]
            if op == "unit":
                return None
            if op == "add":
                left = evaluate(e[1], env, child)
                right = evaluate(e[2], env, child)
                return (left + right) & WORD_MAX
            if op == "is-zero":
                return evaluate(e[1], env, child) == 0
            if op == "if":
                test = evaluate(e[1], env, child)
                return evaluate(e[2] if test else e[3], env, child)
            if op == "begin":
                # Bindings are lexical. Shared cells retain writes to outer roots.
                local = dict(env)
                for stmt in e[1:-1]:
                    statement(stmt, local, child)
                return evaluate(e[-1], local, child)
            actual = evaluate(e[1], env, child)
            param, body = self.defs[op]
            return evaluate(body, {param: [actual]}, child)

        if name not in self.public:
            raise StaticError(f"ineligible public word function {name!r}")
        return evaluate([name, str(argument)], {}, fuel)


# Checked terms evaluate to tuples. A closure captures the lexical environment.
# Conversion opens both corresponding binders with the same fresh neutral value.
TYPE = ("type",)
WORD = ("family", "Word", ())
FN = ("family", "WordFn", ())


def pi(a, b):
    return ("Pi", a, b)


def fresh():
    return ("variable", object())


def equal(a, b):
    if callable(a) and callable(b):
        v = fresh()
        return equal(a(v), b(v))
    if isinstance(a, tuple) and isinstance(b, tuple):
        return len(a) == len(b) and all(equal(x, y) for x, y in zip(a, b))
    return a == b


def describe(v):
    if v[0] in ("core", "word"):
        return str(v[1])
    if v[0] == "family":
        return " ".join([v[1], *(describe(i) for i in v[2])])
    return v[0]


class LF:
    def __init__(self, module):
        self.module = module
        self.kinds = {"Word": TYPE, "WordFn": TYPE,
                      "Returns": pi(FN, lambda f: pi(WORD, lambda n: pi(WORD, lambda y: TYPE)))}
        self.types = {}
        self.vals = {}
        self.replays = {}
        self.theorems = []

    def captured(self, expr, name, env, evaluator=None):
        evaluate = evaluator or self.eval_term
        return lambda value: evaluate(expr, {**env, name: value})

    def eval_type(self, a, env):
        if isinstance(a, str):
            return ("family", a, ())
        if a[0] == "Pi":
            name, dom = binder(a[1])
            return pi(self.eval_type(dom, env), self.captured(a[2], name, env, self.eval_type))
        return ("family", a[0], tuple(self.eval_term(t, env) for t in a[1:]))

    def eval_term(self, t, env):
        if isinstance(t, str):
            if t.isdigit():
                return ("word", number(t))
            return env[t] if t in env else self.vals[t]
        op, *args = t
        if op == "core":
            return ("core", args[0])
        if op == "by-run":
            return ("replay", args[0], number(args[1]), number(args[2]))
        if op == "the":
            return self.eval_term(args[1], env)
        if op == "lam":
            return ("lam", self.captured(args[1], args[0], env))
        if op == "app":
            g, x = (self.eval_term(t, env) for t in args)
            return g[1](x) if g[0] == "lam" else ("app", g, x)
        raise FrontError(f"malformed LF term {t!r}")

    def wellformed(self, a, ctx, env):
        if form(a, "Pi", 2):
            x, dom = binder(a[1])
            ty = self.wellformed(dom, ctx, env)
            self.wellformed(a[2], {**ctx, x: ty}, {**env, x: fresh()})
            return self.eval_type(a, env)
        xs = a if isinstance(a, list) else [a]
        if not xs or not isinstance(xs[0], str) or xs[0] not in self.kinds:
            raise FrontError(f"unknown or malformed LF family {a!r}")
        if isinstance(a, list) and len(xs) == 1:
            raise FrontError("a parenthesized family application needs at least one argument")
        kind = self.kinds[xs[0]]
        for arg in xs[1:]:
            if kind[0] != "Pi":
                raise StaticError("too many family indices")
            self.check(arg, kind[1], ctx, env)
            kind = kind[2](self.eval_term(arg, env))
        if kind != TYPE:
            raise StaticError("missing family index")
        return self.eval_type(a, env)

    def kind(self, k, ctx, env):
        if k == "type":
            return TYPE
        if not form(k, "Pi", 2):
            raise FrontError("expected an LF kind")
        x, dom = binder(k[1])
        ty = self.wellformed(dom, ctx, env)
        self.kind(k[2], {**ctx, x: ty}, {**env, x: fresh()})
        return self.kind_value(k, env)

    def kind_value(self, k, env):
        if k == "type":
            return TYPE
        x, dom = binder(k[1])
        return pi(self.eval_type(dom, env), self.captured(k[2], x, env, self.kind_value))

    def check(self, t, expected, ctx, env):
        if form(t, "lam", 2) and expected[0] == "Pi":
            x, body = binder(t[1:])
            v = fresh()
            self.check(body, expected[2](v), {**ctx, x: expected[1]}, {**env, x: v})
        else:
            actual = self.infer(t, ctx, env)
            if not equal(actual, expected):
                raise StaticError(f"expected {describe(expected)}, obtained {describe(actual)}")

    def infer(self, t, ctx, env):
        if isinstance(t, str):
            if t.isdigit():
                return WORD
            if t in ctx:
                return ctx[t]
            if t in self.types:
                return self.types[t]
            raise FrontError(f"unbound proof name {t!r}")
        if form(t, "the", 2):
            ty = self.wellformed(t[1], ctx, env)
            self.check(t[2], ty, ctx, env)
            return ty
        if form(t, "core", 1) or form(t, "by-run", 3):
            name = t[1]
            if not identifier(name):
                raise FrontError(f"{t[0]} expects a function name, found {name!r}")
            if name not in self.module.defs:
                raise FrontError(f"unresolved executable function {name!r}")
            if name not in self.module.public:
                raise StaticError(f"ineligible public word function {name!r}")
            if t[0] == "core":
                return FN
            n, fuel = number(t[2]), number(t[3])
            key = name, n, fuel
            if key not in self.replays:
                self.replays[key] = self.module.replay(name, n, fuel)
            return ("family", "Returns", (("core", name), ("word", n), ("word", self.replays[key])))
        if form(t, "app", 2):
            g = self.infer(t[1], ctx, env)
            if g[0] != "Pi":
                raise StaticError("application expects a Pi")
            self.check(t[2], g[1], ctx, env)
            return g[2](self.eval_term(t[2], env))
        if form(t, "lam", 2):
            raise StaticError("an LF lambda needs an expected Pi type")
        raise FrontError(f"malformed LF term {t!r}")

    def declare(self, d):
        if not (form(d, "family", 2) or form(d, "rule", 2) or form(d, "theorem", 3)):
            raise FrontError("malformed LF declaration")
        tag, name = d[:2]
        if not identifier(name) or name in self.kinds or name in self.types or name in LF_WORDS:
            raise FrontError(f"duplicate or reserved proof name {name!r}")
        if tag == "family":
            self.kinds[name] = self.kind(d[2], {}, {})
            return
        ty = self.wellformed(d[2], {}, {})
        if tag == "rule":
            head = ty
            while head[0] == "Pi":
                head = head[2](fresh())
            if head[0] != "family" or head[1] in ("Word", "WordFn", "Returns"):
                raise StaticError("a rule must conclude in a user-declared family")
            value = ("rule", name)
        else:
            self.check(d[3], ty, {}, {})
            value = self.eval_term(d[3], {})
            self.theorems.append(name)
        self.types[name] = ty
        self.vals[name] = value


def prepare(source):
    trees = read(source)
    blocks = [x for x in trees if isinstance(x, list) and x[:1] == ["lf"]]
    items = [x for x in trees if not (isinstance(x, list) and x[:1] == ["lf"])]
    checker = LF(WordModule(items))
    for block in blocks:
        for decl in block[1:]:
            try:
                checker.declare(decl)
            except StaticError as err:
                name = decl[1] if isinstance(decl, list) and len(decl) > 1 else "<unnamed>"
                raise StaticError(f"{name}: {err}") from err
    return checker


SAMPLE = Path(__file__).with_name("return-proof.risp")


def demo(source):
    accepted = prepare(source)
    print("Accepted " + ", ".join(accepted.theorems))
    for (name, n, fuel), y in accepted.replays.items():
        print(f"  {name}({n}) = {y}  [replay bound {fuel}]")
    tests = [
        ("wrong claimed result", "(Returns (core inc) 41 42)", "(Returns (core inc) 41 43)", StaticError),
        ("wrong input to the quantified hypothesis", "(app h 41)", "(app h 40)", StaticError),
        ("edited function body", "(add x 1)", "(add x 2)", StaticError),
        ("zero replay bound", "(by-run inc 41 32)", "(by-run inc 41 0)", StaticError),
        ("numeral as core function", "(core inc)", "(core 5)", FrontError),
        ("list as replay function", "(by-run inc 41 32)", "(by-run (add 1 2) 41 32)", FrontError),
        ("unresolved replay function", "(by-run inc 41 32)", "(by-run missing 41 32)", FrontError),
    ]
    for label, before, after, expected_error in tests:
        if source.count(before) != 1:
            raise OutsideTrial(f"--demo expects the accompanying, unedited {SAMPLE.name}")
        try:
            prepare(source.replace(before, after))
        except expected_error as err:
            print(f"Rejected {label}: {type(err).__name__}: {err}")
        else:
            raise RuntimeError(f"unexpected acceptance of {label}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", nargs="?", type=Path, default=SAMPLE)
    parser.add_argument("--demo", action="store_true", help="run the example and check rejected edits")
    args = parser.parse_args()
    source = args.file.read_text(encoding="utf-8")
    if args.demo:
        demo(source)
    else:
        checked = prepare(source)
        print("Accepted " + (", ".join(checked.theorems) or "(no theorems)"))


if __name__ == "__main__":
    try:
        main()
    except (TrialError, OSError, UnicodeError) as err:
        sys.exit(f"{type(err).__name__}: {err}")
    except RecursionError:
        sys.exit("Limit: the Python evaluation or conversion stack was exhausted")
