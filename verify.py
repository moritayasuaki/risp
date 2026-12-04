#!/usr/bin/env python3
"""Run the Rust, Lean, SMT, editor and native conformance gates from the repository root."""
import argparse
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--require-all", action="store_true",
                        help="require every toolchain and conformance observation")
    strict = parser.parse_args().require_all
    python = sys.executable
    if sys.version_info < (3, 10) and (ROOT / ".venv/bin/python").exists():
        python = str(ROOT / ".venv/bin/python")

    def run(*args, directory=ROOT):
        print("+", " ".join(str(a) for a in args), flush=True)
        subprocess.run(args, cwd=directory, check=True)

    def script(path, *args):
        file = ROOT / path
        run(python, "-B", file.name, *args, directory=file.parent)

    previous = ("lf/check_blocks.py", "fuel/replay.py", "fuel-proof/check.py",
                "conformance/check_kernel_smt.py", "draft/test_draft.py")
    script("lf/risp-lf-check.py", "--demo")
    for path in previous:
        script(path)
    flag = ["--require-all"] if strict else []
    script("ownership/verify.py", *flag)
    script("lookup/verify.py", *flag)
    have_rust = bool(shutil.which("cargo") and shutil.which("rustc"))
    have_lean = bool(shutil.which("lean") and shutil.which("lake"))
    if have_rust:
        run("cargo", "build", "--locked", "--offline", "--workspace")
        run("cargo", "test", "--locked", "--offline", "--workspace")
        run(ROOT / "target/debug/risp", "test", "examples/tests", "interpreter/editor/tests", "stdlib/tests")
        script("draft/test_editor.py")
        script("conformance/compare_rust.py")
        script("conformance/library_clients.py")
        script("conformance/everyday_os.py")
        script("conformance/daily_cli.py")
        script("conformance/retry_command.py")
        script("conformance/registry.py")
        if not have_lean:
            script("conformance/native.py")
            script("conformance/io_execution.py")
            script("conformance/binary_io.py")
    if have_lean:
        # The source-linked examples normalize entire programs in Lean. Building
        # these first keeps their peak memory separate from the standard-library proof.
        run("lake", "build", "IOForEach")
        run("lake", "build", "LogFilter")
        run("lake", "build", "FactoryIO")
        run("lake", "build", "CallbackIO")
        run("lake", "build", "IOExamples")
        run("lake", "build")
        script("conformance/axioms.py")
    if have_rust and have_lean:
        run("lake", "env", "lean", "--run", "conformance/StringCases.lean")
        script("conformance/native.py", "--verified")
        script("conformance/io_artifact.py")
        script("conformance/io_execution.py", "--verified")
        script("conformance/binary_io.py", "--verified")
        script("conformance/everyday_verified.py")
        script("conformance/trace.py")
        script("conformance/flow.py")
        script("conformance/core_typing.py")
        script("conformance/core_execution.py")
        script("conformance/check_lf.py")
        script("conformance/check_staging.py")
    if not (have_rust and have_lean):
        print("SKIPPED full workspace verification (requires Rust, Cargo, Lean and Lake)")
        return int(strict)
    print("All configured conformance gates passed.", flush=True)
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except subprocess.CalledProcessError as failure:
        sys.exit(failure.returncode)
