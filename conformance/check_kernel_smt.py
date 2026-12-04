"""Execute both Kernel §18 blocks directly from the specification and check its negative controls."""
from pathlib import Path
import re
import sys

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "lookup" / "tools"))
from check_lookup_induction import solve


def check(block, expected):
    actual = solve(block)
    if actual != expected:
        raise RuntimeError(f"expected solver verdicts {expected}, received {actual}")


def main():
    spec = (ROOT / "spec" / "risp-kernel-spec.md").read_text()
    section = spec.split("### 18. Executable checks", 1)[1].split("### 23.", 1)[0]
    core, cleanup = re.findall(r"^```smt2\n(.*?)^```$", section, re.MULTILINE | re.DOTALL)
    batches = [
        (core, 8, [
            (3, "(fits (and iL iR)", "(fits (or iL iR)"),
            (5, "(=> (and issueA oldB) compatible)", "true"),
            (6, "(+ (- src m) (+ dst m) rest retired)", "(+ src (+ dst m) rest retired)"),
        ]),
        (cleanup, 4, [
            (1, "(in-at pin false continuationUses)", "(in-at false false continuationUses)"),
            (3, "(store heap dest (present nextPayload))", "(store heap dest hole)"),
            (4, "(ownsOnce rhs 0 (+ work oldRoot))", "(ownsOnce rhs 0 work)"),
        ]),
    ]
    for block, count, controls in batches:
        checks = ["unsat"] * count
        check(block, checks)
        for idx, original, changed in controls:
            if block.count(original) != 1:
                raise ValueError(f"cannot locate unique mutation site {original!r}")
            expected = checks.copy()
            expected[idx - 1] = "sat"
            check(block.replace(original, changed), expected)
    print("Kernel §18 passed all 12 obligations and six negative controls.")


if __name__ == "__main__":
    main()
