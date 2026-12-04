#!/usr/bin/env python3
"""Run portable, Rust and Lean checks; use --require-all as a release gate."""
import argparse
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from tools.check_lookup_induction import solver_available

ROOT = Path(__file__).resolve().parent


def run(args, **kw):
    print("+", " ".join(map(str, args)), flush=True)
    return subprocess.run(args, cwd=ROOT, check=True, **kw)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--require-all", action="store_true",
                   help="fail if Rust, Lean or Z3 is unavailable")
    args = p.parse_args()
    run([sys.executable, "-B", "tools/reference.py", "--self-test"])
    run([sys.executable, "-B", "tools/native_check.py"])

    run([sys.executable, "-B", "tools/check_lean_source.py"])

    skipped = []
    if solver_available():
        run([sys.executable, "-B", "tools/check_lookup_induction.py"])
    else:
        skipped.append("lookup induction and mutation checks (Z3 unavailable)")

    rustc = shutil.which("rustc")
    if rustc:
        with tempfile.TemporaryDirectory(prefix="risp-lookup-rust-") as tmp:
            tmp = Path(tmp)
            test_bin, runner = tmp / "tests", tmp / "lookup"
            run([rustc, "--edition=2021", "--test", "src/main.rs", "-o", test_bin])
            run([test_bin], env={**os.environ, "RUSTC": rustc})
            run([rustc, "--edition=2021", "src/main.rs", "-o", runner])
            cases = [
                (["pear", "pear=0", "pear=17"], "(found 0)"),
                (["pear", "apple=4"], "(missing)"),
                (["pear", "apple=4", "--fallback", "9"], "9"),
            ]
            for i, (request, expected) in enumerate(cases):
                interpreted = run([runner, "eval", *request], capture_output=True, text=True)
                rust = tmp / f"case{i}.rs"
                binary = tmp / f"case{i}"
                with rust.open("w", encoding="utf-8") as out:
                    run([runner, "emit", *request], stdout=out)
                run([rustc, "--edition=2021", rust, "-o", binary])
                compiled = run([binary], capture_output=True, text=True)
                if interpreted.stdout.strip() != expected or compiled.stdout.strip() != expected:
                    raise RuntimeError(f"Rust disagreement for {request!r}")
    else:
        skipped.append("Rust implementation and emitted Safe Rust (rustc unavailable)")

    lean = shutil.which("lean")
    if lean:
        proof = run([lean, "lean/Lookup.lean"], capture_output=True, text=True)
        print(proof.stdout, end="")
        print(proof.stderr, end="", file=sys.stderr)
        if "sorryAx" in (proof.stdout + proof.stderr):
            raise RuntimeError("a lookup theorem depends on sorryAx")
    else:
        skipped.append("Lean proof scripts (lean unavailable)")

    for label in skipped:
        print("SKIPPED:", label)
    if args.require_all and skipped:
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
