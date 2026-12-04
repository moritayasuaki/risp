#!/usr/bin/env python3
"""Check the inductive lookup model using a Z3 executable or its native library."""

import ctypes
from ctypes.util import find_library
from pathlib import Path
import shutil
import subprocess

MODEL = Path(__file__).with_name("lookup_induction.smt2")


def solver_available():
    return bool(shutil.which("z3") or find_library("z3"))


def solve(text):
    binary = shutil.which("z3")
    if binary:
        result = subprocess.run([binary, "-in", "-smt2"], input=text, text=True,
                                capture_output=True, check=True, timeout=75)
        return result.stdout.split()

    name = find_library("z3")
    if not name:
        raise SystemExit("Z3 is unavailable. Install the executable or libz3.")
    lib = ctypes.CDLL(name)
    ptr, string = ctypes.c_void_p, ctypes.c_char_p
    for function, inputs, output in [
        ("Z3_mk_config", [], ptr), ("Z3_del_config", [ptr], None),
        ("Z3_mk_context", [ptr], ptr), ("Z3_del_context", [ptr], None),
        ("Z3_eval_smtlib2_string", [ptr, string], string),
    ]:
        fn = getattr(lib, function)
        fn.argtypes = inputs
        fn.restype = output
    config = lib.Z3_mk_config()
    context = lib.Z3_mk_context(config)
    lib.Z3_del_config(config)
    try:
        answer = lib.Z3_eval_smtlib2_string(context, text.encode("ascii"))
        return answer.decode("ascii").split()
    finally:
        lib.Z3_del_context(context)


def check_mutant(base, label, old, new, witness):
    if base.count(old) != 1:
        raise ValueError(f"cannot uniquely locate mutation site for {label}")
    mutant = base.replace(old, new)
    observed = solve(mutant + "\n" + witness + "\n(check-sat)\n")
    if observed != ["sat"]:
        raise AssertionError(f"{label}: expected a counterexample, got {observed}")


def main():
    text = MODEL.read_text(encoding="ascii")
    observed = solve(text)
    if observed != ["unsat"] * 6:
        raise AssertionError(f"expected six discharged obligations, got {observed}")
    base, _ = text.split("; BEGIN OBLIGATIONS\n")
    head_hit = "(found (payload t))"
    check_mutant(
        base, "discard zero", head_hit,
        "(ite (= (payload t) #x00000000) missing (found (payload t)))",
        "(assert (not (foundLaw q #x00000000 (row q #x00000000 empty))))",
    )
    check_mutant(
        base, "prefer a later duplicate", head_hit,
        "(ite (and ((_ is row) (rest t)) (= (label (rest t)) q)) "
        "(found (payload (rest t))) (found (payload t)))",
        "(assert (distinct (lookup q (row q #x00000000 (row q #x00000001 empty))) "
        "(found #x00000000)))",
    )
    check_mutant(
        base, "stop early on a different key", "(lookup q (rest t))", "missing",
        "(assert (distinct k q))\n"
        "(assert (not (missingLaw q (row k w (row q v empty)))))",
    )
    print("Lookup induction: 6 unsat obligations; 3 faulty variants gave sat counterexamples.")


if __name__ == "__main__":
    main()
