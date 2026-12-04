"""Exercise everyday host operations through the interpreter and a deployed Risp script."""
import os
from pathlib import Path
import stat
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
RISP = ROOT / "target/debug/risp"

SOURCE = r'''
(import "std/os" file-kind with-temp-file)
(def inspect () ((path String)) (Result Unit)
  (begin (let-ok info (try-file-info path))
    (print (format-i64 (field (field info 1) 0)))
    (print (format-i64 (field (field info 1) 1)))
    (ok (print (file-kind info)))))
(def timed () ((program String) (cwd String) (mode String)) (Result U32)
  (begin
    (let args (list String "child.py" (string-concat mode "")))
    (let ms (if (string-equal mode "timeout") 500 5000))
    (let-ok p (try-run-process-with program args cwd
      (map-put (map-empty String) "RISP_CHILD_VALUE" "雪") ms))
    (print (field (field p 1) 0))
    (eprint (field (field p 1) 1))
    (ok (field p 0))))
(def scope () ((marker String) (mode String)) (Result Unit)
  (begin
    (let marker-copy (string-concat marker ""))
    (let result ((inst with-temp-file Unit) (lambda ((p String)) (Result Unit)
       (begin
         (let-ok saved (try-write-file marker-copy (string-concat p "")))
         (let-ok wrote (try-append-file (string-concat p "") "private"))
         (if (string-equal mode "abort") (ok (print (read-file "")))
             (if (string-equal mode "failed") (err Unit "callback failed")
                 (ok (print (read-file p)))))))))
    (print (file-kind (file-info (read-file marker))))
    result))
(def main () ((mode String) (a String) (b String)) (Result U32)
  (if (string-equal mode "inspect")
      (begin (let-ok ignored (inspect a)) (ok 0))
  (if (string-equal mode "contains")
      (begin (let-ok inside (try-path-within a b)) (ok (if inside 0 3)))
  (if (string-equal mode "replace")
      (begin (let-ok saved (try-replace-copy a b)) (ok 0))
  (if (string-equal mode "append")
      (begin (let-ok wrote (try-append-file a b)) (ok 0))
  (if (string-equal mode "clock")
      (begin (let-ok before (try-unix-time)) (let-ok slept (try-sleep-ms 30))
             (print (format-i64 before)) (print (format-i64 (unix-time))) (ok 0))
  (if (string-equal mode "scoped")
      (begin (let-ok ignored (scope a b)) (ok 0))
  (if (string-equal mode "temp")
      (begin (let tmp (temp-file)) (print (string-concat tmp "")) (drop (read-line)) (ok 0))
      (timed a b mode)))))))))
'''

CHILD = r'''
import os, sys, time
from pathlib import Path
mode = sys.argv[1]
if mode in ("timeout", "inherited") and hasattr(os, "fork"):
    if os.fork() == 0:
        for _ in range(500):
            if Path("release").exists(): break
            time.sleep(.01)
        Path("released").touch()
        os._exit(0)
if mode == "timeout":
    Path("direct-pid").write_text(str(os.getpid()))
    time.sleep(30)
elif mode != "inherited":
    print(os.environ["RISP_CHILD_VALUE"])
    sys.stderr.write("x" * 200000)
    sys.exit(7)
'''


def run(cmd, status=0):
    result = subprocess.run(cmd, capture_output=True, timeout=15)
    assert result.returncode == status, (cmd, result.returncode, result.stderr[-1000:])
    return result.stdout, result.stderr


def main():
    with tempfile.TemporaryDirectory(prefix="risp-everyday-") as directory:
        root = Path(directory).resolve()
        src = root / "host.risp"
        src.write_text(SOURCE)
        exe = root / "host"
        run([RISP, "build", src, "-o", exe])
        comparison = root / "comparison.rs"
        comparison.write_bytes(run([RISP, "metadata", src])[0])
        run([os.environ.get("RUSTC", "rustc"), "--edition=2024", "--crate-type=lib", "-Awarnings",
             comparison, "-o", root / "comparison.rlib"])
        guide = (ROOT / "spec/everyday-os.md").read_text()
        example = root / "scratch.risp"
        demo = root / "scratch"
        example.write_text(guide.split("```lisp\n", 1)[1].split("```", 1)[0])
        run([RISP, "build", example, "-o", demo])
        for command in ([RISP, example], [demo]):
            assert run([*command, "Hello, world!"]) == (b"Hello, world!\n", b"")
        log_source = ROOT / "examples/append-log.risp"
        logger = root / "logger"
        run([RISP, "build", log_source, "-o", logger])
        for command in ([RISP, log_source], [logger]):
            logfile = root / "run.log"
            logfile.write_bytes(b"prior entry\n")
            start = int(time.time())
            for message in ("started job", "completed 雪"):
                assert run([*command, logfile, message]) == (b"", b"")
            prior, *new = logfile.read_text().splitlines()
            assert prior == "prior entry" and len(new) == 2
            for line, expected in zip(new, ("started job", "completed 雪")):
                seconds, text = line.split(" ", 1)
                assert start <= int(seconds) <= int(time.time()) and text == expected
            assert run([*command, root, "cannot append to a directory"], 1)[1]
        assert run([RISP, "effects", src, "timed"])[0] == b"(print eprint run-process-with)\n"
        assert run([RISP, "effects", src, "scope"])[0] == b"(print read-file write-file remove-file file-info append-file temp-file)\n"
        (root / "child.py").write_text(CHILD)
        for cli in ([RISP, src], [exe]):
            path = root / "text"
            path.unlink(missing_ok=True)
            assert run([*cli, "inspect", path, ""])[0] == b"0\n0\nmissing\n"
            run([*cli, "append", path, "first"])
            run([*cli, "append", path, "雪"])
            assert path.read_bytes() == "first雪".encode()
            os.utime(path, (1700000000, 1700000000))
            assert run([*cli, "inspect", path, ""])[0] == b"8\n1700000000\nfile\n"
            assert run([*cli, "inspect", root, ""])[0].endswith(b"\ndirectory\n")
            assert run([*cli, "append", root, "ignored"], 1)[1]
            payload = root / "payload.bin"
            target = root / "target.bin"
            payload.write_bytes(bytes(range(256)) * 1024)
            if os.name == "posix":
                payload.chmod(0o750)
            target.unlink(missing_ok=True)
            run([*cli, "replace", payload, target])
            assert target.read_bytes() == payload.read_bytes()
            if os.name == "posix":
                assert stat.S_IMODE(target.stat().st_mode) == 0o750
            run([*cli, "replace", target, target])
            assert target.read_bytes() == payload.read_bytes()
            member = root / "untouched"
            member.write_bytes(b"keep")
            target.unlink()
            os.link(member, target)
            run([*cli, "replace", payload, target])
            assert member.read_bytes() == b"keep" and target.read_bytes() == payload.read_bytes()
            assert run([*cli, "replace", root / "never-existed", target], 1)[1]
            assert target.read_bytes() == payload.read_bytes()
            existing_dir = root / "existing-dir"
            existing_dir.mkdir(exist_ok=True)
            assert run([*cli, "replace", payload, existing_dir], 1)[1]
            assert existing_dir.is_dir() and not list(root.glob("risp-temp-*"))
            run([*cli, "contains", root, root])
            run([*cli, "contains", root / "missing/next", root / "missing"])
            run([*cli, "contains", root / "backup-other", root / "backup"], 3)
            if os.name == "posix":
                alias = root / "alias"
                alias.symlink_to(root, target_is_directory=True)
                assert run([*cli, "inspect", alias, ""])[0].endswith(b"\nsymlink\n")
                run([*cli, "contains", alias / "new/dir", root])
                run([*cli, "contains", alias / "../outside", root], 3)
                alias.unlink()
                alias.symlink_to(member)
                assert run([*cli, "replace", alias, target], 1)[1]
                run([*cli, "replace", payload, alias])
                assert not alias.is_symlink() and alias.read_bytes() == payload.read_bytes()
                assert member.read_bytes() == b"keep"
                alias.unlink()
                alias.symlink_to(root / "absent")
                assert run([*cli, "contains", alias / "child", root], 1)[1]
                alias.unlink()
                if root.with_name(root.name.upper()).exists():
                    run([*cli, "contains", root / "new/file", root.with_name(root.name.upper()) / "new"])

            start = time.monotonic()
            before = int(time.time())
            ticks = list(map(int, run([*cli, "clock", "", ""])[0].splitlines()))
            assert before <= ticks[0] <= ticks[1] <= int(time.time()) and time.monotonic() >= start + .025

            marker = root / "marker"
            for mode, status in (("ok", 0), ("failed", 1), ("abort", 1)):
                stdout, stderr = run([*cli, "scoped", marker, mode], status)
                temp = Path(marker.read_text())
                assert not temp.exists() and not temp.parent.exists()
                if mode == "ok":
                    assert stdout == b"private\nmissing\n" and not stderr
                elif mode == "failed":
                    assert stdout == b"missing\n" and stderr == b"callback failed\n"
                else:
                    assert b"read-file" in stderr
            p = subprocess.Popen([*cli, "temp", "", ""], stdin=subprocess.PIPE, stdout=subprocess.PIPE)
            try:
                temp = Path(os.fsdecode(p.stdout.readline().rstrip(b"\n")))
                assert temp.is_file()
                if os.name == "posix":
                    assert stat.S_IMODE(temp.stat().st_mode) & 0o077 == 0
                    assert stat.S_IMODE(temp.parent.stat().st_mode) & 0o077 == 0
                p.communicate(input=b"done\n", timeout=5)
                assert p.returncode == 0 and not temp.parent.exists()
            finally:
                if p.poll() is None:
                    p.kill()
                    p.wait()
            stdout, stderr = run([*cli, "process", sys.executable, root], 7)
            assert stdout == "雪\n\n".encode() and stderr == b"x" * 200000 + b"\n"
            (root / "release").unlink(missing_ok=True)
            (root / "released").unlink(missing_ok=True)
            start = time.monotonic()
            try:
                _, stderr = run([*cli, "timeout", sys.executable, root], 1)
                assert b"timed out after 500 ms" in stderr
                assert time.monotonic() - start < 3, "timeout waited for an inherited output handle"
            finally:
                (root / "release").touch()
            if os.name == "posix":
                pid = int((root / "direct-pid").read_text())
                try:
                    os.kill(pid, 0)
                except ProcessLookupError:
                    pass
                else:
                    raise AssertionError(f"timed-out child still running: {pid}")
                for _ in range(200):
                    if (root / "released").exists():
                        break
                    time.sleep(.01)
                assert (root / "released").exists()
                (root / "release").unlink(missing_ok=True)
                (root / "released").unlink(missing_ok=True)
                try:
                    start = time.monotonic()
                    run([*cli, "inherited", sys.executable, root])
                    assert time.monotonic() - start < 3, "waited for a grandchild's inherited descriptors"
                finally:
                    (root / "release").touch()
                for _ in range(200):
                    if (root / "released").exists():
                        break
                    time.sleep(.01)
                assert (root / "released").exists()
    print("Both execution modes passed file metadata, append, path aliases, clocks, temporary cleanup and child deadline checks.")


if __name__ == "__main__":
    main()
