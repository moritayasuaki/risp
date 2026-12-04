#!/usr/bin/env python3
"""Independent, standard-library-only oracle for the Risp typed-lookup profile.

Run with --self-test from any working directory. Both engines consume the
same resolved program. The second generates Python functions and executes
them through CPython's compiler; it does not call the expression evaluator.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass, field
from pathlib import Path
import re


class ProfileError(Exception):
    pass


class ReadError(ProfileError):
    pass


class FrontError(ProfileError):
    pass


class StaticError(ProfileError):
    pass


class InterfaceError(ProfileError):
    pass


class Limit(ProfileError):
    pass


IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_-]*\Z")
WORD = re.compile(r"[0-9]+\Z")
SPECIAL_ATOMS = {"bool->datum", "u32->datum", "symbol->datum"}
BASES = {"U32", "Bool", "Symbol", "Datum"}
KEYWORDS = set("""
    module import export variant make case def view Copy Pair Fn mut shared unique
    ref ref-mut project field if begin let let-mut borrow assign-root replace-place
    write-ref touch drop via share reborrow unit symbol quote pair cons add is-zero
    symbol-equal bool->datum u32->datum symbol->datum lambda invoke load fn-val inst
    match-datum match-ref nil bool num sym Unit
""".split()) | BASES
DATUM_ARMS = (("nil", ()), ("bool", ("Bool",)), ("num", ("U32",)),
              ("sym", ("Symbol",)), ("cons", ("Datum", "Datum")))


def spelling(value):
    return isinstance(value, str) and (IDENT.fullmatch(value) or value in SPECIAL_ATOMS)


def read(source):
    if not source.isascii():
        raise ReadError("non-ASCII source")
    stack = [[]]
    for token in re.findall(r";[^\n]*|[()]|[^(); \t\n\r]+", source):
        if token.startswith(";"):
            continue
        if token == "(":
            if len(stack) > 128:
                raise Limit("front: source nesting")
            stack.append([])
        elif token == ")":
            if len(stack) == 1:
                raise ReadError("unexpected closing parenthesis")
            child = stack.pop()
            stack[-1].append(child)
        else:
            if WORD.fullmatch(token):
                digits = token.lstrip("0") or "0"
                if len(digits) > 10 or int(digits) >= 2**32:
                    raise ReadError("word literal is out of range")
                token = digits
            elif token not in ("#t", "#f") and not spelling(token):
                raise ReadError(f"bad token {token!r}")
            stack[-1].append(token)
    if len(stack) != 1:
        raise ReadError("unclosed list")
    if len(stack[0]) != 1:
        raise FrontError("a file must contain one module")
    return stack[0][0]


def sequence(x, message):
    if not isinstance(x, list):
        raise FrontError(message)
    return x


def identifier(x):
    if not spelling(x) or x in KEYWORDS:
        raise FrontError(f"invalid binding name {x!r}")
    return x


def form(x, head, length):
    return isinstance(x, list) and len(x) == length and x[0] == head


def require(condition, message):
    if not condition:
        raise StaticError(message)


@dataclass
class Unit:
    name: str
    local: dict = field(default_factory=dict)
    imports: list = field(default_factory=list)
    exports: list | None = None
    visible: dict = field(default_factory=dict)


@dataclass
class Function:
    unit: Unit
    name: str
    raw: list
    index: int
    params: list = field(default_factory=list)
    result: object = None
    body: object = None


@dataclass
class Variant:
    unit: Unit
    name: str
    raw: list
    key: tuple
    arms: list = field(default_factory=list)


@dataclass(frozen=True)
class Node:
    op: str
    data: object = None
    children: tuple = ()


@dataclass(frozen=True)
class Tagged:
    ty: object
    tag: int
    fields: tuple = ()


class Program:
    def __init__(self, sources):
        self.units = {}
        self.functions = []
        self.variants = {}
        for source in sources:
            raw = read(source)
            if not isinstance(raw, list) or len(raw) < 2 or raw[0] != "module":
                raise FrontError("expected module")
            unit = Unit(identifier(raw[1]))
            if unit.name in self.units:
                raise FrontError(f"duplicate module {unit.name}")
            self.units[unit.name] = unit
            for decl in raw[2:]:
                self.declare(unit, decl)
            if unit.exports is None:
                raise FrontError("missing export declaration")

        if not self.units:
            raise FrontError("at least one module is required")
        done, visiting = set(), set()

        def link(unit):
            if unit.name in visiting:
                raise FrontError("import cycle")
            if unit.name in done:
                return
            visiting.add(unit.name)
            unit.visible = unit.local.copy()
            for name in unit.exports:
                if name not in unit.local:
                    raise FrontError(f"unknown export {name}")
            for module, names in unit.imports:
                dep = self.units.get(module)
                if dep is None:
                    raise FrontError(f"unknown module {module}")
                link(dep)
                for name in names:
                    if name not in dep.exports or name in unit.visible:
                        raise FrontError(f"ambiguous or unavailable import {module}.{name}")
                    unit.visible[name] = dep.local[name]
            visiting.remove(unit.name)
            done.add(unit.name)

        for unit in self.units.values():
            link(unit)
        for variant in self.variants.values():
            names = set()
            for arm in variant.raw:
                if not isinstance(arm, list) or len(arm) not in (1, 2):
                    raise FrontError("constructor takes zero or one scalar")
                name = identifier(arm[0])
                if name in names:
                    raise FrontError("duplicate constructor")
                names.add(name)
                fields = tuple(self.type_of(variant.unit, t) for t in arm[1:])
                require(all(t in ("U32", "Bool", "Symbol") for t in fields), "scalar payload required")
                variant.arms.append((name, fields))
        for f in self.functions:
            _, _, _, params, result, _ = f.raw
            names = set()
            for p in sequence(params, "expected parameter list"):
                if not isinstance(p, list) or len(p) != 2:
                    raise FrontError("expected (name type)")
                name = identifier(p[0])
                if name in names:
                    raise FrontError("duplicate parameter")
                names.add(name)
                f.params.append((name, self.type_of(f.unit, p[1])))
            f.result = self.type_of(f.unit, result)
        for f in self.functions:
            body, body_type = self.check(f, f.raw[-1], f.params, set())
            require(body_type == f.result, f"wrong result in {f.name}")
            f.body = body

    def declare(self, unit, raw):
        if not isinstance(raw, list) or not raw:
            raise FrontError("expected declaration")
        head = raw[0]
        if head == "export":
            if unit.exports is not None:
                raise FrontError("duplicate export declaration")
            unit.exports = [identifier(x) for x in raw[1:]]
            if len(set(unit.exports)) != len(unit.exports):
                raise FrontError("duplicate exported name")
            return
        if head == "import" and len(raw) >= 3:
            unit.imports.append((identifier(raw[1]), [identifier(x) for x in raw[2:]]))
            return
        if head == "variant" and len(raw) >= 3:
            name = identifier(raw[1])
            key = (unit.name, name)
            entry = Variant(unit, name, raw[2:], key)
            self.variants[key] = entry
        elif form(raw, "def", 6) and raw[2] == []:
            name = identifier(raw[1])
            entry = Function(unit, name, raw, len(self.functions))
            self.functions.append(entry)
        else:
            raise FrontError("unsupported declaration")
        if name in unit.local:
            raise FrontError(f"duplicate declaration {name}")
        unit.local[name] = entry

    def type_of(self, unit, name):
        if not isinstance(name, str):
            raise FrontError("expected type name")
        if name in BASES:
            return name
        entry = unit.visible.get(name)
        if not isinstance(entry, Variant):
            raise FrontError(f"unknown type {name}")
        return entry.key

    def check(self, f, raw, env, used):
        if isinstance(raw, str):
            if WORD.fullmatch(raw):
                return Node("lit", int(raw)), "U32"
            if raw in ("#t", "#f"):
                return Node("lit", raw == "#t"), "Bool"
            for i in reversed(range(len(env))):
                name, ty = env[i]
                if name == raw:
                    if ty == "Datum":
                        require(i not in used, f"use after move of {raw}")
                        used.add(i)
                    return Node("var", i), ty
            raise FrontError(f"unbound local {raw}")
        if not raw or not isinstance(raw[0], str):
            raise FrontError("bad expression")
        head, *args = raw
        if form(raw, "symbol", 2):
            if not spelling(args[0]):
                raise FrontError("expected literal symbol")
            return Node("lit", args[0]), "Symbol"
        if form(raw, "if", 4):
            test, ty = self.check(f, args[0], env, used)
            require(ty == "Bool", "if guard must be Bool")
            after_yes, after_no = used.copy(), used.copy()
            yes, a = self.check(f, args[1], env, after_yes)
            no, b = self.check(f, args[2], env, after_no)
            require(a == b, "branch types differ")
            used.update(after_yes | after_no)
            return Node("if", children=(test, yes, no)), a
        if form(raw, "symbol-equal", 3):
            children = []
            for arg in args:
                e, ty = self.check(f, arg, env, used)
                require(ty == "Symbol", "symbol-equal expects symbols")
                children.append(e)
            return Node("eq", children=tuple(children)), "Bool"
        if head in ("make", "case"):
            if len(args) < 2:
                raise FrontError(f"incomplete {head}")
            key = self.type_of(f.unit, args[0])
            if key not in self.variants:
                raise StaticError("expected nominal variant")
            arms = self.variants[key].arms
            if head == "make":
                for index, (tag, fields) in enumerate(arms):
                    if tag == args[1]:
                        require(len(args[2:]) == len(fields), "wrong constructor arity")
                        children = []
                        for arg, expected in zip(args[2:], fields):
                            value, actual = self.check(f, arg, env, used)
                            require(actual == expected, "wrong payload type")
                            children.append(value)
                        return Node("make", (key, index), tuple(children)), key
                raise FrontError(f"unknown constructor {args[1]}")
            scrutinee_raw, arm_rows = args[1], args[2:]
        elif head == "match-datum" and args:
            key, arms = "Datum", DATUM_ARMS
            scrutinee_raw, arm_rows = args[0], args[1:]
        else:
            target = f.unit.visible.get(head)
            if not isinstance(target, Function):
                raise FrontError(f"unsupported or unbound function {head}")
            require(len(args) == len(target.params), "wrong call arity")
            children = []
            for arg, (_, wanted) in zip(args, target.params):
                value, actual = self.check(f, arg, env, used)
                require(actual == wanted, f"wrong argument to {head}")
                children.append(value)
            return Node("call", target.index, tuple(children)), target.result

        scrutinee, actual = self.check(f, scrutinee_raw, env, used)
        require(key == actual, "wrong scrutinee type")
        if len(arm_rows) != len(arms):
            if key == "Datum":
                raise FrontError("match-datum expects five arms")
            raise StaticError("non-exhaustive or extra case arm")
        bodies, counts, branch_types, moved = [], [], [], set()
        for row, (tag, fields) in zip(arm_rows, arms):
            short = key == "Datum" and tag == "nil"
            if not isinstance(row, list) or len(row) != (2 if short else 3) or not isinstance(row[0], str):
                raise FrontError("malformed arm")
            if row[0] != tag:
                if key == "Datum":
                    raise FrontError("malformed datum arm order")
                raise StaticError("missing, repeated, or out-of-order variant arm")
            binders = [] if short else [identifier(n) for n in sequence(row[1], "expected arm binders")]
            if len(binders) != len(fields) or len(set(binders)) != len(binders):
                raise FrontError("invalid arm binders")
            child_state = used.copy()
            body, ty = self.check(f, row[-1], env + list(zip(binders, fields)), child_state)
            bodies.append(body)
            counts.append(len(fields))
            branch_types.append(ty)
            moved.update(i for i in child_state if i < len(env))
        require(all(t == branch_types[0] for t in branch_types), "arm result types differ")
        used.update(moved)
        return Node("match", (len(env), tuple(counts), key), (scrutinee, *bodies)), branch_types[0]

    def exported(self, module, name):
        unit = self.units.get(module)
        if unit is None or name not in unit.exports or not isinstance(unit.local.get(name), Function):
            raise InterfaceError(f"unavailable public function {module}.{name}")
        return unit.local[name]

    def interpret(self, f, args):
        def ev(node, env):
            op, data, c = node.op, node.data, node.children
            if op == "lit":
                return data
            if op == "var":
                return env[data]
            if op == "if":
                return ev(c[1] if ev(c[0], env) else c[2], env)
            if op == "eq":
                return ev(c[0], env) == ev(c[1], env)
            if op == "make":
                return Tagged(*data, tuple(ev(x, env) for x in c))
            if op == "match":
                value = ev(c[0], env)
                return ev(c[1 + value.tag], env + value.fields)
            if op == "call":
                return ev(self.functions[data].body, tuple(ev(x, env) for x in c))
            raise AssertionError(op)
        return ev(f.body, tuple(args))

    def compile(self):
        def emit(node):
            op, data, c = node.op, node.data, node.children
            if op == "lit":
                return repr(data)
            if op == "var":
                return f"v{data}"
            if op == "if":
                return f"({emit(c[1])} if {emit(c[0])} else {emit(c[2])})"
            if op == "eq":
                return f"({emit(c[0])} == {emit(c[1])})"
            if op == "call":
                return f"f{data}({', '.join(map(emit,c))})"
            if op == "make":
                args = "(" + "".join(emit(child) + "," for child in c) + ")"
                return f"Tagged({data[0]!r},{data[1]},{args})"
            if op == "match":
                start, arities, _ = data
                arms = []
                for arm, arity in zip(c[1:], arities):
                    formals = ",".join(f"v{n}" for n in range(start, start + arity))
                    arms.append(f"(lambda {formals}: {emit(arm)})")
                return f"dispatch({emit(c[0])},({','.join(arms)},))"
            raise AssertionError(op)

        def dispatch(value, arms):
            return arms[value.tag](*value.fields)

        source = []
        for f in self.functions:
            params = ",".join(f"v{i}" for i in range(len(f.params)))
            source.append(f"def f{f.index}({params}):\n    return {emit(f.body)}")
        namespace = {"__builtins__": {}, "Tagged": Tagged, "dispatch": dispatch}
        exec(compile("\n".join(source), "<compiled Risp reference>", "exec"), namespace)
        return {f.index: namespace[f"f{f.index}"] for f in self.functions}


def atom(tag, *fields):
    return Tagged("Datum", tag, tuple(fields))


def pair(head, tail):
    return atom(4, head, tail)


def entries(items, tail=None):
    result = atom(0) if tail is None else tail
    for item in reversed(items):
        result = pair(item, result)
    return result


def row(key, word):
    return pair(atom(3, key), atom(2, word))


def sample_cases(program):
    """Cross-engine fixtures as (label, resolved function, arguments, expected value)."""
    lookup = program.exported("app", "lookup")
    default = program.exported("app", "or-default")
    lookup_type = program.variants[lookup.result]
    tags = [tag for tag, _ in lookup_type.arms]
    missing = Tagged(lookup_type.key, tags.index("missing"))
    def found(word):
        return Tagged(lookup_type.key, tags.index("found"), (word,))

    fixtures = [
        ("empty", "a", atom(0), None),
        ("first row", "a", entries([row("a", 8), row("b", 2)]), 8),
        ("last row", "b", entries([row("a", 8), row("b", 2)]), 2),
        ("absent", "x", entries([row("a", 3)]), None),
        ("word zero", "a", entries([row("a", 0)]), 0),
        ("word maximum", "a", entries([row("a", 2**32-1)]), 2**32-1),
        ("first duplicate", "a", entries([row("a", 8), row("a", 9)]), 8),
        ("skip invalid row", "a", entries([atom(1, True), row("a", 3)]), 3),
        ("skip invalid key", "a", entries([pair(atom(2, 8), atom(2, 1)), row("a", 3)]), 3),
        ("skip invalid value", "a", entries([pair(atom(3, "a"), atom(3, "x")), row("a", 4)]), 4),
        ("improper tail stops", "a", entries([row("b", 4)], tail=atom(3, "a")), None),
    ]
    for label, key, table, value in fixtures:
        yield label, lookup, (key, table), missing if value is None else found(value)
        yield label+" with default", default, (key, table, 17), 17 if value is None else value


def serialized(raw):
    if isinstance(raw, list):
        return "(" + " ".join(map(serialized, raw)) + ")"
    return raw


def rejection(kind, fn, *args):
    try:
        fn(*args)
    except kind:
        return
    raise AssertionError(f"expected {kind.__name__}")


def self_test(sources):
    program = Program(sources)
    compiled = program.compile()
    cases = list(sample_cases(program))
    for label, f, args, expected in cases:
        for val in (program.interpret(f, args), compiled[f.index](*args)):
            if val != expected:
                raise AssertionError((label, val, expected))

    def parse_extra(src):
        return Program([*sources, src])

    checks = [
        (InterfaceError, program.exported, "catalog", "walk"),
        (InterfaceError, program.exported, "app", "walk"),
        (FrontError, parse_extra, "(module outside (import catalog walk) (export))"),
        (FrontError, parse_extra, "(module outside (import app lookup lookup) (export))"),
        (FrontError, parse_extra, "(module outside (import app lookup) (export lookup))"),
        (FrontError, parse_extra, "(module hidden (export f f) (def f () () U32 1))"),
        (FrontError, Program, ["(module a (import b fn_b) (export fn_a) (def fn_a () () U32 1))",
                               "(module b (import a fn_a) (export fn_b) (def fn_b () () U32 0))"]),
        (StaticError, parse_extra, "(module other (import catalog Lookup) (export) "
         "(variant Local (missing) (found U32)) (def f () ((x Lookup)) Local x))"),
        (StaticError, parse_extra, "(module other (import catalog Lookup) (export) "
         "(def f () ((x Lookup)) U32 (case Lookup x (found (v) v))))"),
        (StaticError, parse_extra, "(module other (import catalog Lookup) (export) "
         "(def f () () Lookup (make Lookup found #f)))"),
        (ReadError, parse_extra, "(module other (export bad!))"),
        (StaticError, Program, ["(module a (export) "
           "(def both () ((a Datum) (b Datum)) Datum a) "
           "(def test () ((x Datum)) Datum (both (if #t x x) x)))"]),
    ]
    for kind, fn, *args in checks:
        rejection(kind, fn, *args)

    # Remove an arm from the shipped app module, even though its helper is private.
    def remove_arm(x):
        if not isinstance(x, list):
            return False
        if x and x[0] == "case":
            x.pop()
            return True
        return any(remove_arm(y) for y in x)

    trees = [read(s) for s in sources]
    app_tree = next(t for t in trees if t[1] == "app")
    assert remove_arm(app_tree), "expected an exhaustive match in the shipped application"
    rejection(StaticError, Program, [serialized(t) for t in trees])
    swapped = Program(list(reversed(sources)))
    swapped_compiled = swapped.compile()
    for _, f, args, expected in sample_cases(swapped):
        assert swapped_compiled[f.index](*args) == swapped.interpret(f, args) == expected
    assert run_request(program, "apple", ["apple=0"], "7") == "0"
    assert run_request(program, "pear", ["apple=0"], "7") == "7"
    assert run_request(program, "pear", [], "0") == "0"
    bad_inputs = [
        ("1", [], None), ("pear", ["=5"], None), ("pear", ["apple"], None),
        ("pear", ["apple=-1"], None), ("pear", ["apple=4294967296"], None),
        ("pear", [], "-1"), ("pear", [], "4294967296"), ("pear", [], ""),
    ]
    for key, rows, fallback in bad_inputs:
        rejection(InterfaceError, run_request, program, key, rows, fallback)
    print(f"{len(cases)} lookup/default observations agree in the interpreter and compiled Python; "
          f"{len(checks)+1} rejection cases passed; reversed file order passed.")
    print(f"3 host fallback cases and {len(bad_inputs)} invalid host inputs passed.")


def fixture_sources():
    folder = Path(__file__).resolve().parents[1] / "examples"
    return [(folder / name).read_bytes().decode("ascii") for name in ("catalog.risp", "app.risp")]


def display(value, program):
    if type(value) is bool:
        return "#t" if value else "#f"
    if isinstance(value, Tagged):
        if value.ty == "Datum":
            tag = DATUM_ARMS[value.tag][0]
        else:
            tag = program.variants[value.ty].arms[value.tag][0]
        fields = "".join(" " + display(field, program) for field in value.fields)
        return "(" + tag + fields + ")"
    return str(value)


def module_sources(folder):
    paths = sorted(p for p in folder.iterdir() if p.suffix == ".risp")
    if not paths:
        raise FrontError("no .risp compilation units")
    sources = []
    for path in paths:
        try:
            sources.append(path.read_bytes().decode("ascii"))
        except UnicodeDecodeError as err:
            raise ReadError(f"non-ASCII source in {path}") from err
    return sources


def host_word(text):
    if not WORD.fullmatch(text):
        raise InterfaceError("expected an unsigned decimal word")
    digits = text.lstrip("0") or "0"
    if len(digits) > 10 or int(digits) >= 2**32:
        raise InterfaceError("word exceeds U32")
    return int(digits)


def run_request(program, key, row_texts, fallback):
    if not spelling(key):
        raise InterfaceError("expected a Risp symbol as key")
    rows = []
    for item in row_texts:
        name, sep, number = item.partition("=")
        if not sep or not spelling(name):
            raise InterfaceError("expected a valid symbol in key=word")
        rows.append(row(name, host_word(number)))
    args = (key, entries(rows))
    types = ["Symbol", "Datum"]
    name = "lookup"
    if fallback is not None:
        args += (host_word(fallback),)
        types.append("U32")
        name = "or-default"
    function = program.exported("app", name)
    if [ty for _, ty in function.params] != types:
        raise InterfaceError(f"wrong signature for app.{name}")
    interpreted = program.interpret(function, args)
    compiled = program.compile()[function.index](*args)
    if interpreted != compiled:
        raise AssertionError("engines disagree")
    return display(compiled, program)


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--self-test", action="store_true",
                     help="run the shipped two-file example and diagnostic fixtures")
    cli.add_argument("--modules", metavar="DIR", type=Path,
                     help="load all .risp files in DIR (default: shipped examples)")
    cli.add_argument("--fallback", metavar="WORD", action="append",
                     help="call app.or-default with an unsigned 32-bit fallback")
    cli.add_argument("key", nargs="?", help="symbol to look up")
    cli.add_argument("rows", nargs="*", help="table entries of the form key=word")
    args = cli.parse_intermixed_args()
    if args.self_test:
        if args.modules is not None or args.key is not None or args.fallback:
            cli.error("--self-test runs only the shipped fixtures and takes no lookup arguments")
        self_test(fixture_sources())
        return
    if args.key is None:
        cli.error("a lookup key is required")
    if args.fallback and len(args.fallback) != 1:
        cli.error("supply --fallback at most once")
    folder = args.modules if args.modules is not None else Path(__file__).resolve().parents[1] / "examples"
    try:
        program = Program(module_sources(folder))
        print(run_request(program, args.key, args.rows, args.fallback[0] if args.fallback else None))
    except ProfileError as err:
        cli.exit(1, f"{type(err).__name__}: {err}\n")
    except OSError as err:
        cli.exit(1, f"{err}\n")


if __name__ == "__main__":
    main()
