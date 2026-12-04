#!/usr/bin/env python3
"""Executable height oracle on the checked, monomorphic core fixtures in this directory."""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from functools import wraps
import importlib.util
import json
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
MAX_WORD = 2**32 - 1
MOVED = object()


class Exhausted(Exception):
    """The written height bound reached zero before a required judgment."""


class OutsideOracle(ValueError):
    """Input outside the oracle's prechecked fixture language."""


def read(source):
    if not source.isascii():
        raise OutsideOracle("non-ASCII file")
    stack = [[]]
    for token in re.findall(r";[^\n]*|[()]|[^(); \t\r\n]+", source):
        if token.startswith(";"):
            continue
        if token == "(":
            stack.append([])
        elif token == ")":
            if len(stack) < 2:
                raise OutsideOracle("unexpected closing parenthesis")
            parent = stack.pop()
            stack[-1].append(parent)
        elif re.fullmatch(r"[0-9]+", token):
            n = int(token)
            if n > MAX_WORD:
                raise OutsideOracle("word outside U32")
            stack[-1].append(n)
        elif re.fullmatch(r"[a-zA-Z_][a-zA-Z0-9_-]*", token) or token in (
            "#t", "#f", "u32->datum", "bool->datum", "symbol->datum"
        ):
            stack[-1].append(token)
        else:
            raise OutsideOracle(f"unrecognized token {token!r}")
    if len(stack) != 1:
        raise OutsideOracle("unclosed list")
    return stack[0]


@dataclass
class Datum:
    tag: str
    fields: tuple = ()


@dataclass
class Cell:
    value: object


@dataclass
class Pair:
    fields: tuple[Cell, Cell]


@dataclass
class Ref:
    cell: Cell


@dataclass
class Function:
    parameters: list
    body: object


def quote(d):
    if isinstance(d, list):
        tail = Datum("nil")
        for x in reversed(d):
            tail = Datum("cons", (quote(x), tail))
        return tail
    if isinstance(d, int):
        return Datum("num", (d,))
    if d in ("#t", "#f"):
        return Datum("bool", (d == "#t",))
    return Datum("sym", (d,))


def copyable(v):
    if v is MOVED:
        raise OutsideOracle("observed a moved-out place")
    if isinstance(v, Pair):
        return all(copyable(c.value) for c in v.fields)
    return not isinstance(v, Datum)


def copy_value(v):
    if isinstance(v, Pair):
        return Pair(tuple(Cell(copy_value(c.value)) for c in v.fields))
    return v


class Scope:
    def __init__(self, parent=None):
        self.names = dict(parent.names) if parent else {}
        self.owners = []

    def bind(self, name, value):
        if isinstance(value, Ref):
            self.names[name] = value
        else:
            cell = Cell(value)
            self.names[name] = cell
            self.owners.append(cell)


def place(p, scope):
    if isinstance(p, str):
        return scope.names[p]
    if len(p) == 3 and p[0] == "field":
        return place(p[1], scope).value.fields[p[2]]
    raise OutsideOracle(f"unsupported place {p!r}")


def judgment(f):
    """Measure height bottom-up and independently enforce a bound top-down."""
    @wraps(f)
    def enter(vm, *args):
        if vm.bound is not None and len(vm.stack) >= vm.bound:
            raise Exhausted
        vm.stack.append(0)
        try:
            result = f(vm, *args)
        finally:
            largest_child = vm.stack.pop()
        height = 1 + largest_child
        if vm.stack:
            vm.stack[-1] = max(vm.stack[-1], height)
        else:
            vm.height = height
        return result
    return enter


class Machine:
    def __init__(self, program, bound):
        self.bound = bound
        self.stack = []
        self.height = 0
        self.cleaned_datums = 0
        self.defs = {}
        self.views = {}
        for d in program:
            if d[0] == "def" and d[2] == []:
                self.defs[d[1]] = Function(d[3], d[5])
            elif d[0] == "view":
                self.views[d[1]] = (d[3][0][0], d[5])
            else:
                raise OutsideOracle(f"unsupported declaration {d[0]}")

    def clean(self, v):
        if isinstance(v, Pair):
            for c in v.fields:
                self.clean(c.value)
        elif isinstance(v, Datum):
            self.cleaned_datums += 1
            for item in v.fields:
                self.clean(item)

    def leave(self, scope):
        for cell in reversed(scope.owners):
            self.clean(cell.value)

    def call(self, fun, values):
        if len(fun.parameters) != len(values):
            raise OutsideOracle("wrong arity")
        local = Scope()
        for p, v in zip(fun.parameters, values):
            local.bind(p[-2], v)
        answer = self.expr(fun.body, local)
        self.leave(local)
        return answer

    def replay(self, f, n):
        # One synthetic ordinary application. Argument materialization is a literal.
        return self.expr([f, n], Scope())

    def take(self, c):
        if not isinstance(c, Cell):
            raise OutsideOracle("expected an owned place")
        old = c.value
        if copyable(old):
            return copy_value(old)
        c.value = MOVED
        return old

    @judgment
    def marker(self, actual, scope):
        if actual[0] == "share":
            return Ref(place(actual[1], scope))
        return scope.names[actual[1]]

    @judgment
    def view_body(self, v, scope):
        if v[0] == "project":
            base = scope.names[v[1]]
            c = base.cell if isinstance(base, Ref) else base
            for i in v[2:]:
                c = c.value.fields[i]
            return Ref(c)
        if v[0] in ("let", "let-mut"):
            init = self.expr(v[3], scope)
            local = Scope(scope)
            local.bind(v[1], init)
            answer = self.view_body(v[4], local)
            self.leave(local)
            return answer
        raise OutsideOracle("unsupported view body")

    @judgment
    def stmt(self, s, scope):
        op = s[0]
        if op in ("let", "let-mut"):
            scope.bind(s[1], self.expr(s[3], scope))
        elif op == "borrow":
            mode = s[2]
            handle = Ref(place(s[3], scope))
            if isinstance(mode, list):
                if mode[0] != "via":
                    raise OutsideOracle("unknown borrow mode")
                formal, body = self.views[mode[1]]
                local = Scope()
                local.bind(formal, handle)
                handle = self.view_body(body, local)
                self.leave(local)
            scope.bind(s[1], handle)
        elif op in ("assign-root", "replace-place", "write-ref"):
            new = self.expr(s[2], scope)
            c = scope.names[s[1]].cell if op == "write-ref" else place(s[1], scope)
            old, c.value = c.value, new
            self.clean(old)
        elif op == "touch":
            assert isinstance(scope.names[s[1]], Ref)
        elif op == "drop":
            self.clean(self.expr(s[1], scope))
        else:
            raise OutsideOracle(f"unsupported statement {op}")

    @judgment
    def expr(self, e, scope):
        if isinstance(e, int):
            return e
        if isinstance(e, str):
            if e in ("#t", "#f"):
                return e == "#t"
            return self.take(place(e, scope))
        op, *xs = e
        if op == "unit":
            return None
        if op == "symbol":
            return xs[0]
        if op == "quote":
            return quote(xs[0])
        if op == "field":
            return self.take(place(e, scope))
        if op == "load":
            return copy_value(scope.names[xs[0]].cell.value)
        if op == "fn-val":
            return self.defs[xs[0]]
        if op == "lambda":
            return Function(xs[0], xs[2])
        if op == "pair":
            return Pair(tuple(Cell(self.expr(x, scope)) for x in xs))
        if op == "cons":
            return Datum("cons", tuple(self.expr(x, scope) for x in xs))
        if op in ("u32->datum", "bool->datum", "symbol->datum"):
            tag = {"u32->datum":"num","bool->datum":"bool","symbol->datum":"sym"}[op]
            return Datum(tag, (self.expr(xs[0], scope),))
        if op == "add":
            return (self.expr(xs[0], scope) + self.expr(xs[1], scope)) & MAX_WORD
        if op == "is-zero":
            return self.expr(xs[0], scope) == 0
        if op == "symbol-equal":
            return self.expr(xs[0], scope) == self.expr(xs[1], scope)
        if op == "if":
            return self.expr(xs[1] if self.expr(xs[0], scope) else xs[2], scope)
        if op == "begin":
            local = Scope(scope)
            for s in xs[:-1]:
                self.stmt(s, local)
            result = self.expr(xs[-1], local)
            self.leave(local)
            return result
        if op in ("match-ref", "match-datum"):
            borrowed = op == "match-ref"
            d = scope.names[xs[0]].cell.value if borrowed else self.expr(xs[0], scope)
            arm = next(arm for arm in xs[1:] if arm[0] == d.tag)
            local = Scope(scope)
            if d.tag != "nil":
                for name, value in zip(arm[1], d.fields):
                    local.bind(name, Ref(Cell(value)) if borrowed and d.tag == "cons" else value)
            result = self.expr(arm[-1], local)
            self.leave(local)
            return result
        if op == "invoke":
            target = self.expr(xs[0], scope)
            return self.call(target, [self.expr(x, scope) for x in xs[1:]])
        if isinstance(op, str) and op in self.defs:
            args = []
            for x in xs:
                if isinstance(x, list) and x and x[0] in ("share", "reborrow"):
                    args.append(self.marker(x, scope))
                else:
                    args.append(self.expr(x, scope))
            return self.call(self.defs[op], args)
        raise OutsideOracle(f"unsupported expression {e!r}")


def trial_source(program, names):
    """Select complete definitions, retaining all declarations needed by the vectors."""
    return "\n".join(render(d) for d in program if d[1] in names)


def load_trial(path, label):
    spec = importlib.util.spec_from_file_location(label, path.resolve())
    trial = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(trial)
    return trial


def emit_trivial(staged):
    """Construct helper + forwarding wrapper for the single literal-code fixture."""
    [module] = staged
    if len(module) != 4 or module[:3] != ["staged", 1, ["base"]]:
        raise OutsideOracle("oracle covers one directly quoted export")
    keyword, name, inputs, result, code = module[3]
    if keyword != "emit" or inputs != ["U32"] or result != "U32" or code[0] != "code":
        raise OutsideOracle("unrecognized staged fixture")
    _, params, output, body = code
    if output != result or [p[1] for p in params] != inputs:
        raise OutsideOracle("inconsistent staged signature")
    return [
        ["def", "@private", [], params, result, body],
        ["def", name, [], [["x", "U32"]], result, ["@private", "x"]],
    ]


def render(value):
    if isinstance(value, list):
        return "(" + " ".join(render(x) for x in value) + ")"
    return str(value)


def check_vector(program, name, argument, result, minimum):
    measured = Machine(program, None)
    assert measured.replay(name, argument) == result, name
    assert measured.height == minimum, (name, measured.height, minimum)
    for fuel in range(minimum + 4):
        bounded = Machine(program, fuel)
        try:
            observed = bounded.replay(name, argument)
        except Exhausted:
            assert fuel < minimum, (name, fuel)
        else:
            assert fuel >= minimum and observed == result, (name, fuel, observed)
            assert bounded.height == minimum
    return measured.cleaned_datums


def check_trial(trial, source, name, arg, expected, minimum):
    for k in range(minimum + 4):
        claim = f"(lf (theorem point (Returns (core {name}) {arg} {expected}) (by-run {name} {arg} {k})))"
        try:
            checked = trial.prepare(source + "\n" + claim)
        except trial.StaticError as err:
            assert k < minimum and "bound was exhausted" in str(err), (name, k, err)
        else:
            assert k >= minimum and checked.replays[name, arg, k] == expected, (name, k)
    # A sufficient bound must reject a false conclusion.
    wrong = (expected + 1) & MAX_WORD
    try:
        trial.prepare(source + f"\n(lf (theorem point (Returns (core {name}) {arg} {wrong}) "
                      f"(by-run {name} {arg} {minimum})))")
    except trial.StaticError as err:
        assert "bound was exhausted" not in str(err)
    else:
        raise AssertionError("incorrect return claim accepted")


def main():
    if not __debug__:
        raise SystemExit("Run the conformance suite without Python's -O flag.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--spec", type=Path, default=HERE.parent / "risp-replay-fuel.md")
    parser.add_argument("--lf-trial", type=Path,
                        help="also check the overlapping programs through the published LF driver")
    parser.add_argument("--extended-trial", type=Path,
                        help="LF driver with scalar blocks, branches and mutation (auto-detected in the bundle)")
    opts = parser.parse_args()
    text = opts.spec.read_text()
    plain_text, staged_text = re.findall(r"^```lisp\n(.*?)^```", text, re.M | re.S)
    ordinary = read(plain_text)
    residual = emit_trivial(read(staged_text))
    examples = re.findall(r"^\| `([\w-]+)\((\d+)\)` \| (\d+) \| (\d+) \|", text, re.M)
    if not examples:
        raise ValueError("no published example rows")
    # Choose each driver’s documented fragment explicitly. An unexpected failure
    # cannot silently remove an example from that driver's comparison.
    legacy_cases = {"id", "inc", "nested"}
    scalar_cases = legacy_cases | {"flat", "choose"}
    extra_legacy = {"balanced"}
    extra_scalar = {"balanced", "order", "empty-block", "nested-block", "forever",
                    "lazy-branch", "drop-once", "drop-nested"}
    drivers = []
    if opts.lf_trial:
        drivers.append(("previous LF trial", load_trial(opts.lf_trial, "old_trial"),
                        legacy_cases, extra_legacy))
    bundled = HERE.parent / "lf" / "risp-lf-check.py"
    extended = opts.extended_trial or (bundled if bundled.exists() else None)
    if extended:
        drivers.append(("extended LF trial", load_trial(extended, "extended_trial"),
                        scalar_cases, extra_scalar))
    counts = {label: 0 for label, _, _, _ in drivers}
    for name, arg, value, height in examples:
        arg, value, height = map(int, (arg, value, height))
        check_vector(ordinary, name, arg, value, height)
        for label, trial, names, _ in drivers:
            if name in names:
                check_trial(trial, trial_source(ordinary, names), name, arg, value, height)
                counts[label] += 1
    check_vector(residual, "inc", 7, 8, 4)
    for label, trial, _, _ in drivers:
        check_trial(trial, staged_text, "inc", 7, 8, 4)
        counts[label] += 1

    extra = read((HERE / "extra.risp").read_text())
    extra_vectors = json.loads((HERE / "extra.json").read_text())
    cleaned = {}
    for name, arg, value, height in extra_vectors:
        cleaned[name] = check_vector(extra, name, arg, value, height)
        for label, trial, _, names in drivers:
            if name in names:
                check_trial(trial, trial_source(extra, names), name, arg, value, height)
                counts[label] += 1
    assert cleaned["drop-nil"] == 1
    assert cleaned["drop-eight"] == 17
    assert cleaned["swap-before-read"] == 3
    assert cleaned["scope-exit"] == 17

    for bound in (0, 1, 2, 4, 8, 16):
        try:
            Machine(extra, bound).replay("forever", 7)
        except Exhausted:
            continue
        raise AssertionError("finite bound accepted recursive call without a base case")

    # Whole sibling vectors are deliberately long; they have constant height here.
    varied = 0
    for count in (0, 1, 2, 32, 128):
        decl = ["def", "flat", [], [["x", "U32"]], "U32",
                ["begin", *[["drop", ["quote", []]] for _ in range(count)], "x"]]
        assert check_vector([decl], "flat", 7, 7, 4 if count else 3) == count
        varied += 1
    print(f"{len(examples)} published ordinary rows and one staged wrapper checked; "
          f"{len(extra_vectors)} additional source vectors and {varied} sequence lengths passed.")
    print("All tested bounds below the measured height exhaust; the boundary and three larger bounds return the specified word.")
    for label, count in counts.items():
        print(f"{label}: {count} shared vectors passed full LF acceptance/rejection tests, including false claims.")
    if not drivers:
        print("LF comparison skipped (supply --lf-trial PATH or --extended-trial PATH).")


if __name__ == "__main__":
    main()
