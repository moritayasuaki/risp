"""Validate actual Rust traces and corruption controls against the Lean machine."""
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]


def main():
    subprocess.run(["cargo", "build", "--offline", "-p", "risp-interpreter"], cwd=ROOT, check=True)
    subprocess.run(["lake", "build", "ownershipCheck"], cwd=ROOT, check=True)
    runner = ROOT / "target/debug/risp"
    checker = ROOT / ".lake/build/bin/ownershipCheck"
    good_source = ROOT / "ownership/last-use.risp"
    saved_bad = ROOT / "conformance/traces/last-use-wrong-root.trace"
    with tempfile.TemporaryDirectory(prefix="risp-validated-traces-") as d:
        directory = Path(d)
        trace = directory / "events.trace"

        def capture(source, name):
            return subprocess.check_output([runner, "trace", source, name], text=True)

        def validate(source, text, want, prefix=False):
            trace.write_text(text)
            mode = "--validate-prefix" if prefix else "--validate-trace"
            got = subprocess.run([checker, mode, source, trace], capture_output=True, text=True)
            expected = ("Valid\n", 0) if want else ("", 1)
            if (got.stdout, got.returncode) != expected or (not want and not got.stderr.startswith("TraceError")):
                raise AssertionError((mode, source, text, expected, got))

        actual = capture(good_source, "last-use")
        validate(good_source, actual, True)
        rows = actual.splitlines()
        for length in range(1, len(rows)):
            short = "\n".join(rows[:length]) + "\n"
            validate(good_source, short, True, prefix=True)
            validate(good_source, short, False)

        validate(good_source, saved_bad.read_text(), False)
        for before, after in [
            ("(request last-use", "(request other"), ("(event 1 ", "(event 2 "),
            ("last-use 59", "last-use 58"), ("load U32", "issue U32"),
            ("cleanup U32 U32", "cleanup U32 hole"), ("() () exchange", "(0) () exchange"),
            ("() () read", "() (0) read"), ("read U32", "read Bool"),
            ("(word 3)", "(word 4)"),
        ]:
            if before not in actual:
                raise AssertionError(before)
            validate(good_source, actual.replace(before, after, 1), False)
        validate(good_source, "\n".join(rows[:1] + rows[2:]), False)
        validate(good_source, "\n".join(rows[:2] + rows[1:]), False)
        validate(good_source, "\n".join(rows[:1] + [rows[2], rows[1]] + rows[3:]), False)

        # Exercise fresh offsets, wrapping, two locals, touch, last use in RHS and two writes.
        varied = directory / "changed.risp"
        varied.write_text("""; shifts all offsets
(def changed () () U32
  (begin (let-mut a U32 4294967295)
         (borrow cap shared a) (let first U32 (load cap)) (touch cap)
         (assign-root a (add (load cap) 1)) (let second U32 a)
         (assign-root a 2) (add first (add a second))))
""")
        second = capture(varied, "changed")
        if "(return (word 1))" not in second:
            raise AssertionError(second)
        validate(varied, second, True)
        validate(varied, actual, False)
    print("Lean validated two actual Rust returns, all strict prefixes of last-use, and rejected corrupt traces.")


if __name__ == "__main__":
    main()
