"""Checked straight-line Risp fragment with one mutable word root and one shared handle."""
from dataclasses import dataclass
from pathlib import Path
import argparse
import re

HERE = Path(__file__).resolve().parent


class FrontError(Exception):
    pass


class ReadError(Exception):
    pass


class StaticError(Exception):
    pass


class Fault(Exception):
    pass


class OutsideFragment(Exception):
    pass


# Each instruction is built only with U32 operands or a local slot index.
# The solver uses exactly this table for instruction names and stack effects.
EFFECTS = {
    "literal": (0, 1), "root": (0, 1), "local": (0, 1), "read": (0, 1),
    "borrow": (0, 0), "touch": (0, 0), "add": (2, 1), "bind": (1, 0),
    "write": (1, 0),
}
SPECIAL_IDS = {"bool->datum", "u32->datum", "symbol->datum"}
ID = re.compile(r"[A-Za-z_][A-Za-z0-9_-]*\Z")
RESERVED = set("""
def view Unit Bool U32 Symbol Datum Copy Pair Fn mut ref ref-mut project field if begin
let let-mut borrow assign-root replace-place write-ref touch drop shared unique via share
reborrow unit symbol quote pair cons add is-zero symbol-equal lambda invoke load fn-val
inst match-datum match-ref nil bool num sym
""".split()) | SPECIAL_IDS


def read(source):
    if not source.isascii():
        raise ReadError("the source must be ASCII")
    stack = [[]]
    for token in re.findall(r";[^\n]*|[()]|[^(); \t\r\n]+", source):
        if token.startswith(";"):
            continue
        if token == "(":
            stack.append([])
        elif token == ")":
            if len(stack) == 1:
                raise ReadError("unmatched parenthesis")
            tree = stack.pop()
            stack[-1].append(tree)
        elif token.isdigit():
            n = token.lstrip("0") or "0"
            if len(n) > 10 or int(n) > 0xffffffff:
                raise ReadError("word out of range")
            stack[-1].append(int(n))
        elif ID.fullmatch(token) or token in SPECIAL_IDS or token in ("#t", "#f"):
            stack[-1].append(token)
        else:
            raise ReadError(f"invalid token {token!r}")
    if len(stack) != 1:
        raise ReadError("unclosed parenthesis")
    if len(stack[0]) != 1:
        raise OutsideFragment("expected one function")
    return stack[0][0]


def form(e, head, size):
    return isinstance(e, list) and len(e) == size and e[0] == head


def binder(s):
    if not isinstance(s, str) or not ID.fullmatch(s) or s in RESERVED:
        raise FrontError(f"invalid binder {s!r}")
    return s


@dataclass(frozen=True)
class Program:
    initial_word: int
    ops: tuple


def lower(source):
    d = read(source)
    if not form(d, "def", 6) or d[2:5] != [[], [], "U32"]:
        raise OutsideFragment("expected a nullary nongeneric U32 function")
    binder(d[1])
    body = d[5]
    if not isinstance(body, list) or len(body) < 3 or body[0] != "begin":
        raise OutsideFragment("expected an initialized mutable word followed by statements and a result")
    initial = body[1]
    if not form(initial, "let-mut", 4) or initial[2] != "U32" or not isinstance(initial[3], int):
        raise OutsideFragment("first statement must initialize the root with a U32 literal")
    root = binder(initial[1])
    handle = None
    locals_ = {}
    used_names = {root}
    ops = []

    def emit(op, operand=0):
        ops.append((op, operand))

    def expr(e):
        if isinstance(e, int):
            emit("literal", e)
        elif e == root:
            emit("root")
        elif isinstance(e, str) and e in locals_:
            emit("local", locals_[e])
        elif form(e, "load", 2):
            if handle is None or e[1] != handle:
                raise FrontError("load requires the declared handle")
            emit("read")
        elif form(e, "add", 3):
            expr(e[1])
            expr(e[2])
            emit("add")
        elif isinstance(e, str) and e not in ("#t", "#f"):
            raise FrontError(f"unknown or non-owner word {e}")
        else:
            raise OutsideFragment(f"unsupported word expression {e!r}")

    def fresh(s):
        name = binder(s)
        if name in used_names:
            raise OutsideFragment("this fragment requires distinct bindings")
        used_names.add(name)
        return name

    for s in body[2:-1]:
        if form(s, "borrow", 4) and s[2:] == ["shared", root]:
            if handle is not None:
                raise OutsideFragment("one shared borrow is supported")
            handle = fresh(s[1])
            emit("borrow")
        elif form(s, "touch", 2):
            if handle is None or s[1] != handle:
                raise FrontError("touch requires the declared handle")
            emit("touch")
        elif form(s, "let", 4) and s[2] == "U32":
            expr(s[3])
            name = fresh(s[1])
            locals_[name] = len(locals_)
            emit("bind")
        elif form(s, "assign-root", 3) and s[1] == root:
            expr(s[2])
            emit("write")
        else:
            raise OutsideFragment(f"unsupported statement {s!r}")
    expr(body[-1])
    return Program(initial[3], tuple(ops))


def check(program, *, check_write=True):
    """Static stack typing and handle scope, followed by backward loan liveness."""
    height = count = 0
    declared = False
    for op, arg in program.ops:
        pop, push = EFFECTS[op]
        if height < pop or (op == "local" and not 0 <= arg < count):
            raise StaticError("bad word stack or local")
        if (op in ("read", "touch") and not declared) or (op == "borrow" and declared):
            raise StaticError("bad handle scope")
        height += push - pop
        count += (op == "bind")
        declared |= op == "borrow"
    if height != 1:
        raise StaticError("expected one word at return")
    live = False
    for op, _ in reversed(program.ops):
        live = op in ("read", "touch") or (op != "borrow" and live)
        if op == "write" and live and check_write:
            raise StaticError("write while a subsequent shared access keeps the loan live")
    if live:
        raise StaticError("live handle at entry")


def execute(program):
    """Independent ghost epoch monitor. This function never consults liveness facts."""
    root = program.initial_word
    epoch = 0
    stamp = None
    stack = []
    locals_ = []
    for op, arg in program.ops:
        if op in ("read", "touch") and stamp != epoch:
            raise Fault("access through an unissued or stale shared handle")
        if op == "literal":
            stack.append(arg)
        elif op in ("read", "root"):
            stack.append(root)
        elif op == "borrow":
            stamp = epoch
        elif op == "local":
            stack.append(locals_[arg])
        elif op == "bind":
            locals_.append(stack.pop())
        elif op == "add":
            right, left = stack.pop(), stack.pop()
            stack.append((left + right) & 0xffffffff)
        elif op == "write":
            root = stack.pop()
            epoch += 1
        elif op != "touch":
            raise Fault(f"unknown operation {op!r}")
    [answer] = stack
    return answer


def run(source):
    p = lower(source)
    check(p)
    return execute(p)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("file", type=Path)
    try:
        print(run(cli.parse_args().file.read_bytes().decode("ascii")))
    except (FrontError, ReadError, OutsideFragment, StaticError, UnicodeDecodeError) as exc:
        tag = "ReadError" if isinstance(exc, UnicodeDecodeError) else type(exc).__name__
        cli.exit(1, f"{tag}: {exc}\n")
