"""Compare independent source and Safe Rust metadata verdicts for §§1, 6, 10, 14, 17."""
import argparse
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[1]


def compile_case(runner, rustc, source, expected, directory):
    risp = directory / "case.risp"
    image = directory / "case.rs"
    risp.write_text(source)
    verdict = subprocess.run([runner, "check", risp], capture_output=True, text=True)
    source_result = ("accept" if verdict.returncode == 0 else
                     "scope" if "FrontError" in verdict.stderr else
                     "reject" if "StaticError" in verdict.stderr else "inconclusive")
    emitted = subprocess.run([runner, "metadata", risp], capture_output=True, text=True)
    if emitted.returncode:
        if expected == "scope" and source_result == "scope" and "FrontError" in emitted.stderr:
            return
        raise RuntimeError(f"comparison translation failed: {emitted.stderr}")
    image.write_text(emitted.stdout)
    build = subprocess.run([rustc, "--edition=2024", "--crate-type=lib", "--emit=metadata",
                            "--error-format=json", "--crate-name=risp_image", "-Awarnings", image,
                            "-o", directory / "image.rmeta"], capture_output=True, text=True, timeout=60)
    if build.returncode == 0:
        target = "accept"
    elif re.search(r'"code":"E[0-9]{4}"', build.stderr):
        target = "reject"
    else:
        target = "inconclusive"
    if expected != source_result or target != expected:
        (directory / "rustc.txt").write_text(build.stderr)
        raise AssertionError(f"expected {expected}, source {source_result}, target {target}")


def cases():
    spec = (ROOT / "spec" / "risp-kernel-spec.md").read_text()
    for block in re.findall(r"^```lisp\n(.*?)^```$", spec, re.MULTILINE | re.DOTALL):
        first = block.splitlines()[0]
        m = re.fullmatch(r";; (accept|reject|staged-accept|staged-reject|stage-scope-error)\s+(.*)", first)
        if m:
            kind = {"staged-accept": "accept", "staged-reject": "reject",
                    "stage-scope-error": "scope"}.get(m[1], m[1])
            yield m[2].split()[0], block, kind
    for name, kind in [("last-use", "accept"), ("write-before-read", "reject")]:
        yield name, (ROOT / "ownership" / (name + ".risp")).read_text(), kind
    yield "slot-in-lifted-lambda", """
(staged 1 (base)
  (emit run () U32
    (code () U32 (invoke (lambda () U32 (splice () U32 (lift U32 42)))))))
""", "accept"
    yield "lifted-lambda-bad-slot", """
(staged 1 (base)
  (emit run () U32
    (code () U32 (invoke (lambda () U32 (splice () U32 (lift Bool #t)))))))
""", "reject"
    yield "wrong-slot-arity", """
(staged 1 (base)
  (emit run () U32 (code () U32 (splice (Unit) U32 (code ((u Unit)) U32 1)))))
""", "reject"
    yield "empty-and-unary-unit", """
(staged 1 (base)
  (emit run () U32 (code () U32 (splice () U32 (code ((u Unit)) U32 1)))))
""", "reject"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--runner", default=str(ROOT / "target/debug/risp"))
    args = parser.parse_args()
    rustc = os.environ.get("RUSTC", "rustc")
    print(subprocess.check_output([rustc, "--version"], text=True).strip())
    count = 0
    for name, source, expected in cases():
        directory = Path(tempfile.mkdtemp(prefix="risp-compare-"))
        try:
            compile_case(args.runner, rustc, source, expected, directory)
        except Exception as err:
            raise RuntimeError(f"{name}: evidence retained in {directory}: {err}") from err
        shutil.rmtree(directory)
        count += 1
        print(name, expected)
    print(f"{count} source and target comparisons passed.")


if __name__ == "__main__":
    main()
