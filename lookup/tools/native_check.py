#!/usr/bin/env python3
"""Compare reference evaluation with locally compiled C11 for the lookup profile.

This conformance harness consumes the checked, resolved AST from reference.py.
It lowers that AST to C before running the host requests in a native executable.
It requires a C11 compiler (CC or cc) and the Python standard library.
"""
from __future__ import annotations

import json
import os
from pathlib import Path
import shlex
import subprocess
import tempfile

import reference


# Each request owns an arena. Source code cannot observe its storage addresses.
# Datum and variant payloads are immutable after their tag is constructed.
RUNTIME = r'''
#include <inttypes.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum Kind { WORD, BOOLEAN, SYMBOL, TAGGED };
typedef struct Val Val;
struct Val {
    enum Kind kind;
    uint32_t scalar;
    const char *symbol;
    unsigned type_id, tag, count;
    const Val *fields;
};
typedef struct Block Block;
struct Block { Block *previous; Val fields[2]; };
static Block *arena;

static void reset_arena(void) {
    while (arena) {
        Block *old = arena;
        arena = old->previous;
        free(old);
    }
}
static Val word(uint32_t n) { return (Val){.kind=WORD, .scalar=n}; }
static Val boolean(int b) { return (Val){.kind=BOOLEAN, .scalar=(uint32_t)(b != 0)}; }
static Val symbol(const char *s) { return (Val){.kind=SYMBOL, .symbol=s}; }
static Val tagged(unsigned type_id, unsigned tag, unsigned count, Val a, Val b) {
    const Val *fields = NULL;
    if (count > 2) abort();
    if (count) {
        Block *p = malloc(sizeof *p);
        if (!p) { fputs("test arena exhausted\n", stderr); exit(2); }
        p->previous = arena;
        p->fields[0] = a;
        p->fields[1] = b;
        fields = p->fields;
        arena = p;
    }
    return (Val){.kind=TAGGED, .type_id=type_id, .tag=tag, .count=count, .fields=fields};
}
static void print_value(Val v) {
    switch (v.kind) {
    case WORD: printf("w(%" PRIu32 ")", v.scalar); break;
    case BOOLEAN: printf("b(%" PRIu32 ")", v.scalar); break;
    case SYMBOL: printf("s(%s)", v.symbol); break;
    case TAGGED:
        printf("t(%u,%u", v.type_id, v.tag);
        for (unsigned i = 0; i < v.count; ++i) {
            putchar(',');
            print_value(v.fields[i]);
        }
        putchar(')');
        break;
    default: abort();
    }
}
'''


def c_scalar(value):
    if type(value) is bool:
        return f"boolean({int(value)})"
    if type(value) is int and 0 <= value < 2**32:
        return f"word(UINT32_C({value}))"
    if isinstance(value, str) and reference.spelling(value):
        return f"symbol({json.dumps(value, ensure_ascii=True)})"
    raise ValueError(f"invalid scalar in checked program or host request: {value!r}")


class Emitter:
    def __init__(self, program):
        self.program = program
        self.type_ids = {"Datum": 0}
        for i, key in enumerate(program.variants, start=1):
            self.type_ids[key] = i
        self.lines = []
        self.depth = 0
        self.next_local = 0

    def write(self, text):
        self.lines.append("    " * self.depth + text)

    def local(self, initializer=None):
        name = f"r{self.next_local}"
        self.next_local += 1
        suffix = f" = {initializer}" if initializer is not None else ""
        self.write(f"Val {name}{suffix};")
        return name

    def tagged(self, ty, tag, children):
        if len(children) > 2:
            raise ValueError("invalid checked constructor arity")
        args = list(children) + ["(Val){0}"] * (2 - len(children))
        return self.local(f"tagged({self.type_ids[ty]}, {tag}, {len(children)}, {args[0]}, {args[1]})")

    def host(self, value):
        if isinstance(value, reference.Tagged):
            fields = [self.host(x) for x in value.fields]
            return self.tagged(value.ty, value.tag, fields)
        return self.local(c_scalar(value))

    def expr(self, node, env):
        op, data, children = node.op, node.data, node.children
        if op == "lit":
            return self.local(c_scalar(data))
        if op == "var":
            return env[data]
        if op == "call":
            args = [self.expr(arg, env) for arg in children]
            return self.local(f"f{data}({', '.join(args)})")
        if op == "make":
            ty, tag = data
            fields = [self.expr(child, env) for child in children]
            return self.tagged(ty, tag, fields)
        if op == "eq":
            left, right = [self.expr(child, env) for child in children]
            return self.local(f"boolean(strcmp({left}.symbol, {right}.symbol) == 0)")
        if op == "if":
            test, yes, no = children
            condition = self.expr(test, env)
            result = self.local()
            self.write(f"if ({condition}.scalar) {{")
            self.depth += 1
            value = self.expr(yes, env)
            self.write(f"{result} = {value};")
            self.depth -= 1
            self.write("} else {")
            self.depth += 1
            value = self.expr(no, env)
            self.write(f"{result} = {value};")
            self.depth -= 1
            self.write("}")
            return result
        if op == "match":
            start, arities, _ = data
            if start != len(env) or len(children) != len(arities) + 1:
                raise ValueError("inconsistent arm scopes in checked AST")
            scrutinee = self.expr(children[0], env)
            result = self.local()
            self.write(f"if ({scrutinee}.kind != TAGGED) abort();")
            self.write(f"switch ({scrutinee}.tag) {{")
            for index, (arm, arity) in enumerate(zip(children[1:], arities)):
                self.write(f"case {index}: {{")
                self.depth += 1
                self.write(f"if ({scrutinee}.count != {arity}) abort();")
                names = [self.local(f"{scrutinee}.fields[{i}]") for i in range(arity)]
                value = self.expr(arm, env + names)
                self.write(f"{result} = {value};")
                self.write("break;")
                self.depth -= 1
                self.write("}")
            self.write("default: abort();")
            self.write("}")
            return result
        raise ValueError(f"unsupported checked node {op!r}")

    def function_header(self, fn):
        params = ", ".join(f"Val v{i}" for i in range(len(fn.params))) or "void"
        return f"static Val f{fn.index}({params})"

    def emit(self, requests):
        self.write(RUNTIME)
        for fn in self.program.functions:
            self.write(self.function_header(fn) + ";")
        for fn in self.program.functions:
            self.write(self.function_header(fn) + " {")
            self.depth += 1
            value = self.expr(fn.body, [f"v{i}" for i in range(len(fn.params))])
            self.write(f"return {value};")
            self.depth -= 1
            self.write("}")
        self.write("int main(void) {")
        self.depth += 1
        for _, fn, inputs, _ in requests:
            self.write("{")
            self.depth += 1
            args = ", ".join(self.host(value) for value in inputs)
            self.write(f"print_value(f{fn.index}({args}));")
            self.write("putchar('\\n');")
            self.write("reset_arena();")
            self.depth -= 1
            self.write("}")
        self.write("return 0;")
        self.depth -= 1
        self.write("}")
        return "\n".join(self.lines) + "\n"

    def encode_expected(self, value):
        if isinstance(value, reference.Tagged):
            args = [str(self.type_ids[value.ty]), str(value.tag)]
            args.extend(self.encode_expected(field) for field in value.fields)
            return "t(" + ",".join(args) + ")"
        if type(value) is bool:
            return f"b({int(value)})"
        if type(value) is int:
            return f"w({value})"
        if isinstance(value, str):
            return f"s({value})"
        raise ValueError(f"invalid oracle output {value!r}")


def check(program, requests):
    requests = list(requests)
    emitter = Emitter(program)
    source = emitter.emit(requests)
    with tempfile.TemporaryDirectory(prefix="risp-native-check-") as tmp:
        c_file = Path(tmp) / "case.c"
        binary = Path(tmp) / "case"
        c_file.write_text(source, encoding="ascii")
        compiler = shlex.split(os.environ.get("CC", "cc"))
        subprocess.run(compiler + ["-std=c11", "-pedantic-errors", "-O1", str(c_file),
                       "-o", str(binary)], check=True, timeout=60)
        run = subprocess.run([str(binary)], capture_output=True, text=True, check=True, timeout=30)
    observed = run.stdout.splitlines()
    if len(observed) != len(requests):
        raise AssertionError(f"expected {len(requests)} native results, received {len(observed)}")
    for (description, fn, args, expected), native in zip(requests, observed):
        interpreted = program.interpret(fn, args)
        if interpreted != expected or native != emitter.encode_expected(expected):
            raise AssertionError(f"{description}: expected {expected!r}, interpreted {interpreted!r}, native {native!r}")
    return len(observed)


if __name__ == "__main__":
    root = Path(__file__).resolve().parents[1]
    paths = sorted((root / "examples").glob("*.risp"))
    if not paths:
        raise SystemExit("the example modules are missing")
    program = reference.Program([p.read_text(encoding="ascii") for p in paths])
    cases = check(program, reference.sample_cases(program))
    print(f"{cases} native C11 calls agree with the checked-tree interpreter and expected results")
