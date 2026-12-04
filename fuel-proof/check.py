#!/usr/bin/env python3
"""Discharge the ordered-tree induction obligations and check two concrete mutants."""
from pathlib import Path
import re
import sys


HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "tools"))
from z3_solver import solver

OBLIGATIONS = (
    "nil-range-and-threshold",
    "node-range-and-threshold-at-zero",
    "node-range-and-threshold-at-positive-fuel",
    "cons-range-and-threshold",
    "node-monotone",
    "forest-monotone",
    "shared-sibling-counterexample",
    "missing-charge-counterexample",
)


def main():
    source = (HERE / "height.smt2").read_text(encoding="ascii")
    sections = re.split(r"^; obligation: ([\w-]+)\n", source, flags=re.M)
    prelude = sections[0]
    names = tuple(sections[1::2])
    if names != OBLIGATIONS:
        raise ValueError(f"Unexpected obligation set: {names!r}")
    blocks = dict(zip(names, sections[2::2]))
    version, solve = solver()
    verdicts = solve(source)
    if verdicts != ["unsat"] * len(names):
        raise AssertionError(f"Unproved obligation: {dict(zip(names, verdicts))}")
    print(f"{version}: all {len(names)} counterexample queries unsatisfiable.")

    # Each mutant is applied to the actual definition shared by every proof query.
    # Use a *closed* witness independent of the induction hypotheses.
    controls = (
        ("shared-sibling-counterexample", "(and (run t k) (all-run ts k))",
         "(and (run t k) (all-run ts (- k (height t))))"),
        ("missing-charge-counterexample", "(all-run (children t) (- k 1))",
         "(all-run (children t) k)"),
    )
    for name, old, new in controls:
        if prelude.count(old) != 1:
            raise ValueError(f"Cannot apply mutation {name}")
        result = solve(prelude.replace(old, new) + blocks[name])
        if result != ["sat"]:
            raise AssertionError(f"Mutation {name} did not fail: {result}")
        print(f"{name}: changed evaluator admits the counterexample (sat).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
