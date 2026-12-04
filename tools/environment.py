"""Report the effective compilers and check the dependencies used by make check."""
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]


def main():
    if sys.version_info < (3, 10):
        sys.exit("Python 3.10 or later is required.")
    print(sys.version, flush=True)
    for tool in ("rustc", "cargo", "lean", "lake", "cc"):
        if not shutil.which(tool):
            sys.exit(f"Missing build dependency: {tool}")
        subprocess.run([tool, "--version"], cwd=ROOT, check=True)
    from z3_solver import solver
    print(solver()[0], flush=True)


if __name__ == "__main__":
    main()
