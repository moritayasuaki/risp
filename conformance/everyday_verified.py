"""Check emitted everyday I/O modules and exercise the backup policy on the Lean host."""
import json
from pathlib import Path
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
RISP = ROOT / "target/debug/risp"
CHECK = ROOT / ".lake/build/bin/ioCheck"
OBSERVE = ROOT / ".lake/build/bin/ioObserve"
POLICY = ROOT / "examples/backup-policy.risp"
HOST = ROOT / "conformance/everyday-host.risp"


def run(*args, good=True):
    p = subprocess.run(args, text=True, capture_output=True, timeout=45)
    assert (p.returncode == 0) == good, (args, p.stdout, p.stderr)
    return p.stdout


def text(value):
    return "(string " + json.dumps(value, ensure_ascii=False) + ")"


def main():
    with tempfile.TemporaryDirectory(prefix="risp-daily-proof-") as temp:
        tmp = Path(temp)
        unit = tmp / "out.rs"
        scenario = tmp / "scenario.json"

        def observe(src, entry, args=(), **devices):
            scenario.write_text(json.dumps(dict(entry=entry, args=args, **devices)))
            return json.loads(run(OBSERVE, src, scenario))

        for src in (HOST, POLICY):
            unit.write_text(run(RISP, "emit", src))
            assert run(CHECK, "module", src, unit).strip() == "verified"
        # The mutation would make a preview write instead of printing its selection.
        original = unit.read_text()
        assert "host.print(" in original
        unit.write_text(original.replace("host.print(", "host.remove_file(", 1))
        run(CHECK, "module", POLICY, unit, good=False)
        for preview in (True, False):
            args = ["(boolean #t)" if preview else "(boolean #f)", *map(text, ["note", "backup/note", "backup"])]
            world = dict(files={"note": [0, 255, 65]}, signals=[0, 1], signalsEnabled=True)
            report = observe(POLICY, "backup-apply", args, **world)
            assert report["status"] == "ok" and report["pending"]
            assert report["stdout"] == list(b"note\n")
            if preview:
                assert report["requests"] == ["print"] and report["files"] == world["files"]
                assert "backup" not in report["directories"]
                broken = observe(POLICY, "backup-apply", args, **world,
                                 faults=[dict(at=0, kind="writePrefix", count=2, message="output full")])
                assert broken["status"] == "error" and broken["stdout"] == list(b"no")
                assert broken["files"] == world["files"] and broken["directories"] == report["directories"]
            else:
                assert report["requests"] == ["make-dir", "replace-copy", "print"]
                assert report["files"]["backup/note"] == world["files"]["note"]
        for kind, tick, expected in [("file", -1, False), ("file", 0, True),
                                     ("file", 1, True), ("symlink", 1, False)]:
            args = [text(kind), f"(i64 {tick:+d})", "(i64 +0)"]
            report = observe(POLICY, "backup-recent", args)
            assert report["value"] == ("(boolean #t)" if expected else "(boolean #f)")
            assert not report["requests"]
        assert run(RISP, "effects", ROOT / "examples/backup.risp", "backup-plan").strip() == "(glob file-info unix-time path-within)"
        assert observe(HOST, "wait-second", wallMillis=-500)["value"] == "(i64 +0)"
        assert observe(HOST, "stat", [text("x")], metadata={"x": dict(kind="symlink", size=7, modified=-1)})["value"] == (
            '(pair (string "symlink") (pair (i64 +7) (i64 -1)))')
        assert observe(HOST, "under", [text("alias/x"), text("root")],
                       resolvedPaths={"alias/x": "/a/x", "root": "/a"})["value"] == "(boolean #t)"
        append = observe(HOST, "append-log", [text("log"), text("é!")], files={"log": [255]},
                         faults=[dict(at=0, kind="writePrefix", count=1, message="disk full")])
        assert append["status"] == "error" and append["files"]["log"] == [255, 0xc3]
        files = {"src": [0,255], "dst": [33]}
        failed = observe(HOST, "safe-copy", [text("src"), text("dst")], files=files,
                         faults=[dict(at=0, kind="writePrefix", count=1, message="disk full")])
        assert failed["status"] == "error" and failed["files"] == files
        scratch = observe(HOST, "scratch", tempPaths=["tmpfile"])
        assert scratch["value"] == text("tmpfile") and scratch["files"] == {"tmpfile": []}
        args = [text("task"), "(list)", text("/job"), '(map ((string "LANG") (string "C")))', "(word 25)"]
        fixture = dict(program="task", args=[], cwd="/job", env={"LANG": "C"}, timeoutMs=25,
                       error="deadline exceeded", files={"marker": [1]})
        child = observe(HOST, "child", args, configuredProcesses=[fixture])
        assert child["status"] == "error" and child["files"] == {"marker": [1]}
    print("Lean checked the emitted backup policy and everyday I/O, cutoff selection, previews, file failures and child replies.")


if __name__ == "__main__":
    main()
