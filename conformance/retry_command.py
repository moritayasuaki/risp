"""Exercise the retry package, its checked-in lock, callback behavior and literal child invocations."""
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
RISP = ROOT / "target/debug/risp"
SOURCE = ROOT / "registry/sources/retry"
EXAMPLE = ROOT / "examples/retry-command"

CHILD = '''import json, sys, time
from pathlib import Path
mode, filename, *words = sys.argv[1:]
path = Path(filename)
with path.open("a") as f:
    f.write(json.dumps([time.monotonic_ns(), words]) + "\\n")
n = len(path.read_text().splitlines())
if mode == "timeout":
    time.sleep(10)
elif mode == "fail" or (mode == "second" and n == 1):
    sys.stdout.write(f"out{n} ")
    sys.stderr.write(f"err{n} ")
    sys.exit(n + 3)
else:
    sys.stdout.write("done")
'''


def run(cmd, cwd, timeout=30):
    return subprocess.run(cmd, cwd=cwd, capture_output=True, text=True, timeout=timeout,
                          env={**os.environ, "RISP_REGISTRY": str(cwd / "absent-registry")})


def ok(cmd, cwd):
    p = run(cmd, cwd)
    assert p.returncode == 0, (cmd, p.stdout, p.stderr)
    return p.stdout


def read(path):
    return [json.loads(line) for line in path.read_text().splitlines()]


def check_commands(cmd, root, helper):
    root.mkdir()
    words = ["two words", "", "--timeout-ms", "$(touch should-not-exist)", ";", "雪"]
    counter = root / "calls"
    child = [sys.executable, helper]
    def attempt(*options, mode, timeout=12):
        return run([*cmd, *options, "--", *child, mode, counter, *words], root, timeout)

    p = attempt("--attempts", "4294967295", "--delay-ms", "60000", mode="success", timeout=10)
    assert (p.returncode, p.stdout, p.stderr) == (0, "done", ""), (p.returncode, p.stdout, p.stderr)
    assert [row[1] for row in read(counter)] == [words]
    counter.unlink()

    p = attempt("--attempts", "3", "--delay-ms", "80", mode="second")
    assert (p.returncode, p.stdout, p.stderr) == (0, "out1 done", "err1 "), (p.stdout, p.stderr)
    rows = read(counter)
    assert [r[1] for r in rows] == [words, words] and rows[1][0] - rows[0][0] >= 80_000_000
    counter.unlink()

    p = attempt("--attempts=2", "--delay-ms=0", mode="fail")
    assert (p.returncode, p.stdout, p.stderr) == (1, "out1 out2 ", f"err1 err2 {sys.executable} exited with status 5\n")
    assert len(read(counter)) == 2
    counter.unlink()

    for args, reason in [(["--attempts=0"], "attempts must be positive"),
                         (["--attempts=-1"], "invalid value"), (["--delay-ms=bad"], "invalid value"),
                         (["--timeout-ms=4294967296"], "exceeds U32")]:
        p = attempt(*args, mode="success")
        assert p.returncode == 1 and reason in p.stderr and not counter.exists(), (args, p.stderr)
    p = attempt("--attempts=2", "--delay-ms=0", "--timeout-ms=650", mode="timeout", timeout=12)
    assert p.returncode == 1 and "timed out after 650 ms" in p.stderr and len(read(counter)) == 2, p.stderr
    assert not (root / "should-not-exist").exists()


def main():
    with tempfile.TemporaryDirectory(prefix="risp-retry-") as tmp:
        root = Path(tmp)
        app = root / "app"
        shutil.copytree(EXAMPLE, app)
        helper = root / "child probe.py"
        helper.write_text(CHILD)
        assert "retry 1.0.0" in ok([RISP, "pkg", "search", "retry", "--registry", "builtin"], root)
        archive = root / "retry.rpk"
        ok([RISP, "pkg", "pack", archive], SOURCE)
        assert archive.read_bytes() == (ROOT / "registry/retry-1.0.0.rpk").read_bytes()
        assert "retry 1.0.0" in ok([RISP, "pkg", "list"], app)
        assert ok([RISP, "effects", SOURCE / "src/lib.risp", "retry"], root) == "(sleep-ms (row 2))\n"
        assert "--delay-ms MS" in ok([RISP, app / "main.risp", "--help"], root)
        binary = root / "retry-command"
        ok([RISP, "build", app / "main.risp", "-o", binary], root)
        for index, cmd in enumerate(([RISP, app / "main.risp"], [binary])):
            check_commands(cmd, root / f"work-{index}", helper)

        # Capturing a path in a returned callback keeps its write in the later invocation row.
        src = app / "value.risp"
        src.write_text('''(import "pkg/retry" retry)
(def writer () ((path String)) (Result (Fn (String) Unit))
  ((inst retry (Fn (String) Unit)) 1 0 (lambda () (Result (Fn (String) Unit))
    (ok (lambda ((text String)) Unit (write-file path text))))))
(def main () ((text String) (path String)) (Result Unit)
  (begin (let-ok value ((inst retry String) 4294967295 60000 (lambda () (Result String) (ok text))))
         (let-ok save (writer path))
         (drop (invoke save (string-concat value "")))
         (ok (print value))))''')
        value_exe = root / "value"
        ok([RISP, "build", src, "-o", value_exe], root)
        assert ok([RISP, "effects", src, "writer"], root) == "(sleep-ms)\n"
        assert ok([RISP, "effects", src, "writer", "--stage", "1"], root) == "(write-file)\n"
        for index, cmd in enumerate(([RISP, src], [value_exe])):
            path = root / f"captured-{index}"
            assert ok([*cmd, "owned value", path], root) == "owned value\n"
            assert path.read_text() == "owned value"
    print("Retry package contents, offline locks, callback effects, bounded attempts, delays and child deadlines passed.")


if __name__ == "__main__":
    main()
