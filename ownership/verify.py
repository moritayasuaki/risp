#!/usr/bin/env python3
"""Check local induction obligations with Z3 and execute the two §1 programs."""
import argparse
import os
import shutil
import subprocess
import tempfile
from pathlib import Path
import sys

import last_use as vm

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "tools"))
from z3_solver import solver


PREAMBLE = """
(set-logic ALL)
(define-sort Word () (_ BitVec 32))
(declare-const sh Int) (declare-const sn Int) (declare-const sd Bool)
(declare-const dh Int) (declare-const dn Int) (declare-const issued Bool)
(declare-const epoch Int) (declare-const stamp Int)
(declare-const root Word) (declare-const snapshot Word) (declare-const rhs Word)
(declare-const index Int) (declare-const liveAfter Bool)
(define-fun OK ((s Int) (n Int) (d Bool) (h Int) (m Int) (a Bool)
                (e Int) (q Int) (w Word) (v Word) (live Bool)) Bool
  (and (>= s 0) (>= n 0) (= s h) (= n m) (= d a)
       (>= e 0) (=> a (and (>= q 0) (<= q e)))
       (=> live (and a (= e q) (= w v)))))
"""


def equation(name, sort, expression):
    return f"(define-fun {name} () {sort} {expression})\n"


# Each row describes the runtime operand stack independently of the checker table.
# Contents of every slot are words; an arbitrary rhs overapproximates the word
# removed by write. Arithmetic is total on the SMT word sort.
MACHINE = {
    "literal": (0, "(+ dh 1)"), "root": (0, "(+ dh 1)"), "local": (0, "(+ dh 1)"),
    "read": (0, "(+ dh 1)"), "touch": (0, "dh"), "borrow": (0, "dh"),
    "add": (2, "(- dh 1)"), "bind": (1, "(- dh 1)"), "write": (1, "(- dh 1)"),
}


def operation(op, mutation=None):
    take, give = vm.EFFECTS[op]
    dyn_min, after_depth = MACHINE[op]
    static = [f"(>= sh {take})"]
    dynamic = [f"(>= dh {dyn_min})"]
    if op == "local":
        if mutation != "skip-local-index":
            static.append("(and (>= index 0) (< index sn))")
        dynamic.append("(and (>= index 0) (< index dn))")
    if op in ("read", "touch"):
        static.append("sd")
        dynamic.append("(and issued (= stamp epoch))")
    if op == "borrow":
        static.append("(not sd)")
    uses = op in ("read", "touch") and mutation != "forget-use"
    live = "true" if uses else ("false" if op == "borrow" else "liveAfter")
    if op == "write" and mutation != "skip-write-guard":
        static.append("(not liveBefore)")
    if op == "add" and mutation == "underflow":
        static[0] = "(>= sh 1)"
    formulas = [
        ("liveBefore", "Bool", live),
        ("sdNext", "Bool", "true" if op == "borrow" else "sd"),
        ("typed", "Bool", "(and " + " ".join(static) + ")"),
        ("pre", "Bool", "(OK sh sn sd dh dn issued epoch stamp root snapshot liveBefore)"),
        ("safeStep", "Bool", "(and " + " ".join(dynamic) + ")"),
    ]
    # Distinct verifier row for the write authorization at this exact point.
    permission = "(not liveBefore)" if op == "write" else "true"
    formulas.append(("permission", "Bool", permission))
    sh = f"(+ (- sh {take}) {give})"
    sn = "(+ sn 1)" if op == "bind" else "sn"
    dn = "(+ dn 1)" if op == "bind" else "dn"
    assigned = "true" if op == "borrow" else "issued"
    epoch = "(+ epoch 1)" if op == "write" else "epoch"
    stamp = "epoch" if op == "borrow" else "stamp"
    if op == "borrow" and mutation == "wrong-stamp":
        stamp = "(+ epoch 1)"
    word = "rhs" if op == "write" else "root"
    snapshot = "root" if op == "borrow" else "snapshot"
    after = f"(OK {sh} {sn} sdNext {after_depth} {dn} {assigned} {epoch} {stamp} {word} {snapshot} liveAfter)"
    formulas.append(("post", "Bool", after))
    return "".join(equation(*items) for items in formulas)


def prove():
    version, solve = solver()

    def assert_verdict(name, body, expected="unsat"):
        got = solve(PREAMBLE + body + "\n(check-sat)\n")
        if got != [expected]:
            raise RuntimeError(f"{name}: expected {expected}, solver returned {got}")

    assert MACHINE.keys() == vm.EFFECTS.keys()
    entry = "(OK 0 0 false 0 0 false 0 0 root snapshot false)"
    assert_verdict("entry", f"(assert (not {entry}))")
    for op in vm.EFFECTS:
        defs = operation(op)
        # A backward induction on the suffix establishes liveBefore => in scope.
        back = "(and typed (=> liveAfter sdNext) liveBefore (not sd))"
        assert_verdict(f"{op} scope", defs + f"(assert {back})")
        # Forward induction for arbitrary accepted predecessor and successor facts.
        forward = "(and pre typed (not (and safeStep permission post)))"
        assert_verdict(f"{op} preservation and progress", defs + f"(assert {forward})")
    assert_verdict("final word", """
        (assert (OK sh sn sd dh dn issued epoch stamp root snapshot false))
        (assert (= sh 1)) (assert (not (= dh 1)))
        """)
    controls = [
        ("write", "skip-write-guard"), ("read", "forget-use"),
        ("borrow", "wrong-stamp"), ("add", "underflow"), ("local", "skip-local-index"),
    ]
    for op, change in controls:
        query = operation(op, change) + "(assert (and pre typed (not (and safeStep permission post))))"
        assert_verdict(f"mutation {change}", query, "sat")
    print(f"{version}: {2 + 2*len(vm.EFFECTS)} induction obligations unsat;"
          f" {len(controls)} mutation controls sat.")


def rejects(exc, operation, *args, **kwargs):
    try:
        operation(*args, **kwargs)
    except exc:
        return
    raise AssertionError(f"expected {exc.__name__} from {operation.__name__}")


def smoke():
    good = (HERE / "last-use.risp").read_text()
    bad = (HERE / "write-before-read.risp").read_text()
    assert vm.run(good) == 3
    rejects(vm.StaticError, vm.run, bad)
    for text in [bad, bad.replace("assign-root x 2", "assign-root x 1")]:
        program = vm.lower(text)
        vm.check(program, check_write=False)
        rejects(vm.Fault, vm.execute, program)
    # A final right-hand use is allowed before the same assignment's write.
    assert vm.run(good.replace("(let n U32 (load r))\n    (assign-root x 2)\n    (add n x)",
                               "(assign-root x (add (load r) 1))\n    x")) == 2
    assert vm.run(good.replace("U32 1)", "U32 4294967295)")) == 1
    rejects(vm.StaticError, vm.run, good.replace("(add n x)", "(touch r)\n    (add n x)"))
    print("last-use returns 3; reordered write rejected. Removing the guard admits a stale read,"
          " including after a same-value write. Final RHS use, wrapping add and touch passed.")


def lean_checks(required):
    lean = shutil.which("lean")
    if not lean:
        if required:
            sys.exit("Lean is required by --require-all.")
        print("SKIPPED: Lean ownership proof and source fixtures (lean unavailable)")
        return
    with tempfile.TemporaryDirectory(prefix="risp-ownership-lean-") as tmp:
        out = Path(tmp) / "LastUse.olean"
        def audit_module(source, namespace, theorems, *options):
            result = subprocess.run([lean, *options, source], cwd=HERE, text=True,
                                    stdout=subprocess.PIPE, check=True, env=dict(os.environ, LEAN_PATH=tmp))
            print(result.stdout, end="")
            assumptions = {"propext", "Classical.choice", "Quot.sound"}
            for theorem in theorems:
                name = f"'{namespace}.{theorem}'"
                lines = [line for line in result.stdout.splitlines() if line.startswith(name)]
                if len(lines) != 1:
                    raise AssertionError(f"missing or repeated axiom report for {name}")
                line, = lines
                if line == f"{name} does not depend on any axioms":
                    continue
                prefix = f"{name} depends on axioms: ["
                if not line.startswith(prefix) or not line.endswith("]"):
                    raise AssertionError(f"unexpected Lean audit: {line}")
                if set(line[len(prefix):-1].split(", ")) - assumptions:
                    raise AssertionError(f"unexpected dependencies in {line}")

        reader = HERE.parent / "kernel/lean/CoreReader.lean"
        subprocess.run([lean, "-o", str(Path(tmp)/"CoreReader.olean"), reader.name],
                       cwd=reader.parent, check=True)
        audit_module("LastUse.lean", "Risp.LastUse",
                     ["step_safe", "last_use_prefix_safety", "last_use_safety"], "-o", out)
        audit_module("Cleanup.lean", "Risp.Cleanup", ["exchange_cleanup_safety", "cleanup_finishes"])
        audit_module("Trace.lean", "Risp.LastUse.Trace", ["validator_sound", "legal_return"],
                     "-o", Path(tmp) / "Trace.olean")
        audit_module("FlowSafety.lean", "Risp.Flow",
                     ["footprint_overlap", "graph_prefix_safety", "checked_graph_safe", "dispatch_pin_live", "projected_permission"],
                     "-o", Path(tmp) / "FlowSafety.olean")
        audit_module("Loans.lean", "Risp.Loans", ["checked_loans_safe", "live_authorities_compatible"])

        env = dict(os.environ, LEAN_PATH=tmp)
        for fixture, code, expected in [("last-use.risp", 0, "3"),
                                        ("write-before-read.risp", 1, "StaticError")]:
            proc = subprocess.run([lean, "--run", "Main.lean", fixture], cwd=HERE, env=env,
                                  text=True, capture_output=True)
            outcome = proc.stdout.strip() if code == 0 else proc.stderr.split(":", 1)[0].strip()
            if proc.returncode != code or outcome != expected:
                raise AssertionError(f"{fixture}: {proc.returncode}, {proc.stdout!r}, {proc.stderr!r}")
            print(f"Lean {fixture}: {expected}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--require-all", action="store_true", help="require Lean in addition to Z3")
    args = parser.parse_args()
    if not __debug__:
        sys.exit("Run without Python -O to enable the fixture assertions.")
    smoke()
    prove()
    lean_checks(args.require_all)
