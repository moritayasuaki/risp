"""Exercise declarative arguments and the recent-files backup in both execution modes."""
import os
from pathlib import Path
import stat
import subprocess
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
RISP = ROOT / "target/debug/risp"
BACKUP = ROOT / "examples/backup.risp"


def run(command, cwd, *args, error=None):
    p = subprocess.run([*command, *args], cwd=cwd, capture_output=True, text=True, timeout=90)
    if error is None:
        assert (p.returncode, p.stderr) == (0, ""), (args, p.stdout, p.stderr)
    else:
        assert p.returncode != 0 and error in p.stderr, (args, p.returncode, p.stdout, p.stderr)
    return p.stdout


def commands(source, build_dir):
    binary = build_dir / source.stem
    run([RISP], build_dir, "build", source, "-o", binary)
    return ([RISP, source], [binary])


def snapshot(root):
    """Ignore access times; include contents and metadata of files, symlinks and directories."""
    result = {}
    for base, dirs, files in os.walk(root, followlinks=False):
        for name in [".", *dirs, *files]:
            path = Path(base) / name
            s = path.lstat()
            payload = os.readlink(path) if stat.S_ISLNK(s.st_mode) else None
            if stat.S_ISREG(s.st_mode):
                payload = path.read_bytes()
            result[path.relative_to(root)] = (s.st_mode, s.st_size, s.st_mtime_ns, payload)
    return result


def check_backup(command, root):
    work = root / "incoming"
    nested = work / "logs"
    nested.mkdir(parents=True)
    files = {"now.log": b'\0\xff\n', "logs/same.log": b"nested", "same.log": b"top",
             "ignored.txt": b"txt", "old.log": b"aged"}
    for name, contents in files.items():
        (work / name).write_bytes(contents)
    old = time.time() - 3 * 86400
    os.utime(work / "old.log", (old, old))
    (work / "folder.log").mkdir()
    (work / "linked.log").symlink_to("now.log")
    (work / "broken.log").symlink_to("missing")
    (work / "linked-dir").symlink_to("logs", target_is_directory=True)
    selected = "logs/same.log\nnow.log\nsame.log\n"

    before = snapshot(root)
    help_text = run(command, work, "--help")
    assert help_text.startswith("Usage: backup [OPTIONS] PATTERN\n")
    assert all(option in help_text for option in ("--since AGE", "--dry-run", "--output DIR", "-h, --help"))
    assert run(command, work, "-h") == help_text
    assert run(command, work, "--since", "24h", "--dry-run", "*.log") == "now.log\nsame.log\n"
    assert run(command, work, "--dry-run", "**/*.log") == selected
    assert run(command, work, "--since", "1s", "no-match-*.log") == ""
    for args, error in [
        ([], "missing argument PATTERN"), (["x", "y"], "unexpected argument y"),
        (["--missing"], "unknown option"), (["--since"], "missing value"),
        (["--since", "--dry-run", "x"], "missing value"), (["--dry-run=yes", "x"], "flag takes no value"),
        (["--since", "1w", "x"], "invalid value"), (["--since", "9999999999999999999h", "x"], "oversized"),
        (["--since", "99999999999999999d", "x"], "too large"),
        (["--output", ".", "*.log"], "working directory"), (["--output", "..", "*.log"], "working directory"),
        (["--output=", "*.log"], "directory name"),
    ]:
        run(command, work, *args, error=error)
    assert snapshot(root) == before, "help, previews, empty selection and invalid commands must leave all files alone"

    assert run(command, work, "--since=1d", "**/*.log") == selected
    dest = work / "backup"
    assert {p.relative_to(dest).as_posix(): p.read_bytes() for p in dest.rglob("*") if p.is_file()} == {
        name: files[name] for name in selected.splitlines()}
    before = snapshot(root)
    assert run(command, work, "--output", "./backup/", "**/*.log", "--dry-run") == selected
    assert snapshot(root) == before
    assert run(command, work, "**/*.log") == selected
    assert not (dest / "backup").exists()
    absolute = root / "external backup"
    assert run(command, work, f"--output={absolute}", "*.log") == "now.log\nsame.log\n"
    assert (absolute / "now.log").read_bytes() == files["now.log"]

    # An existing link deeper in the destination makes the entire plan fail before the first copy.
    (work / "z.log").write_bytes(b"new")
    unrelated = root / "untouched"
    unrelated.write_bytes(b"original")
    (dest / "z.log").symlink_to(unrelated)
    before = snapshot(root)
    run(command, work, "**/*.log", error="unsafe destination component")
    assert snapshot(root) == before
    (dest / "z.log").unlink()
    os.link(unrelated, dest / "z.log")
    run(command, work, "z.log")
    assert (dest / "z.log").read_bytes() == b"new"
    assert (work / "z.log").read_bytes() == b"new"
    assert unrelated.read_bytes() == b"original"
    (dest / "logs/same.log").unlink()
    (dest / "logs").rmdir()
    (dest / "logs").symlink_to(work / "logs", target_is_directory=True)
    (work / "alias").symlink_to(dest, target_is_directory=True)
    before = snapshot(root)
    run(command, work, "**/*.log", error="unsafe destination component")
    run(command, work, "--output", "alias/", "*.log", error="expected a directory")
    assert snapshot(root) == before


def check_cli(build_dir):
    for name in ("cli-parse", "cli-help"):
        assert run([RISP], build_dir, "effects", ROOT / "stdlib/cli.risp", name) == "()\n"
    source = build_dir / "options.risp"
    source.write_text('''(import "std/cli")
(def options () () (List (List String))
  (list (List String)
    (cli-checked-option "--count" "N" "0" "-?[0-9]+" "Signed count")
    (cli-option "--label" "TEXT" "" "A label")
    (cli-flag "--quiet" "Quiet")
    (cli-argument "SOURCE" "Input") (cli-rest "EXTRA" "Other arguments")))
(def main () ((argv (List String))) (Result Unit)
  (begin (let-ok parsed (cli-parse (options) argv)) (let opts (field parsed 0))
         (print (map-get-or opts "--count" "missing"))
         (print (map-get-or opts "--label" "missing"))
         (print (if (map-has opts "--quiet") "quiet" "loud"))
         (ok (print (string-join (field parsed 1) "|")))))
''')
    for command in commands(source, build_dir):
        assert run(command, build_dir, "--count", "-12", "--quiet", "--label=x=y", "--", "-h", "two words", "") == (
            "-12\nx=y\nquiet\n-h|two words|\n")
        assert run(command, build_dir, "input", "--label", "", "--count=9", "--count=7") == "7\n\nloud\ninput\n"
        run(command, build_dir, "--count=12x", "a", error="invalid value for --count")
        run(command, build_dir, "a", "--unknown", error="unknown option --unknown")

    schemas = {
        '(cli-flag "--help" "bad")': "invalid option name",
        '(cli-flag "--x" "x") (cli-option "--x" "X" "" "x")': "duplicate argument",
        '(cli-checked-option "--x" "N" "missing" "[0-9]+" "")': "invalid value",
        '(cli-checked-option "--x" "N" "1" "[" "")': "invalid validation pattern",
        '(cli-rest "TAIL" "") (cli-argument "AFTER" "")': "positional after rest",
    }
    for decls, error in schemas.items():
        source.write_text(f'''(import "std/cli")
(def main () () (Result Unit)
  (begin (let-ok parsed (cli-parse (list (List String) {decls}) (list String))) (ok (unit))))''')
        run([RISP, source], build_dir, error=error)


def main():
    with tempfile.TemporaryDirectory(prefix="risp-daily-cli-") as tmp:
        root = Path(tmp)
        assert run([RISP], root, "effects", BACKUP, "backup-plan") == "(glob file-info unix-time path-within)\n"
        check_cli(root)
        for i, command in enumerate(commands(BACKUP, root)):
            check_backup(command, root / f"run-{i}")
    print("Declarative options, help, recent-file selection, read-only previews and native backups passed.")


if __name__ == "__main__":
    main()
