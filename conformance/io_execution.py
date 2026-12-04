"""Compare interpreter and emitted executables on process I/O, including synchronized signals."""
import argparse
import errno
from dataclasses import dataclass
from functools import partial
import json
import os
from pathlib import Path
import re
import selectors
import signal
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[1]
RIS = ROOT / "target/debug/risp"
TIMEOUT = 20

# The path and content arguments both read stdin. Swapping their evaluation
# changes the file read, the file written, and subsequent output.
ORDER = '''(def run () () Unit
  (begin (drop (write-file (read-line) (read-file (read-line))))
         (drop (print (read-file "out")))
         (drop (write-file "out" (read-line)))
         (eprint (read-file "out"))))
'''

FAIL = '''(def run () () Unit
  (begin (drop (write-file "saved" "✓"))
         (drop (print "committed"))
         (drop (eprint "reading"))
         (drop (print (read-file (read-line))))
         (write-file "unreachable" "late")))
'''

POLL = '''(def poll () () Unit
  (if (signal-pending) (print "pending") (print "clear")))
(def round () () Unit
  (begin (drop (print "ready")) (drop (read-line)) (drop (poll)) (poll)))
(def run () () Unit (begin (drop (round)) (round)))
'''


@dataclass
class Artifact:
    source: Path
    entry: str
    args: tuple
    commands: tuple


def build(tmp, label, source, entry, traps=False, *, args=(), verified):
    path = tmp / (label + ".risp")
    path.write_bytes(source.encode())
    emitted = subprocess.run([RIS, "emit", path, entry, *args], capture_output=True, timeout=TIMEOUT)
    if emitted.returncode:
        raise AssertionError(f"{label} emit failed: {emitted.stderr!r}")
    rust = tmp / (label + ".rs")
    rust.write_bytes(emitted.stdout)
    exe = tmp / (label + (".exe" if os.name == "nt" else ""))
    if verified:
        subprocess.run([ROOT / ".lake/build/bin/ioCheck", "call", path, rust, entry, *args],
                       check=True, timeout=TIMEOUT, stdout=subprocess.DEVNULL)
    opts = []
    if traps:
        opts = ["--cfg", "risp_trap_int", "--cfg", "risp_trap_term", "--extern",
                f"risp_signals={ROOT / 'target/debug/librisp_signals.rlib'}"]
    subprocess.run([os.environ.get("RUSTC", "rustc"), "--edition=2021", "-Awarnings",
                    *opts, rust, "-o", exe], check=True, timeout=60)
    flags = ["--trap-int", "--trap-term"] if traps else []
    return Artifact(path, entry, args, ([RIS, "run", path, entry, *flags, *args], [exe]))


def normalized_error(stderr, flavor):
    """Separate the wrapper diagnostic from bytes the Risp program actually wrote."""
    pattern = rb"HostError at byte (\d+): ([a-z-]+): (.+)"
    prefix, sep, last = stderr.removesuffix(b"\n").rpartition(b"\n")
    m = re.fullmatch(pattern, last)
    if not m:
        raise AssertionError(f"{flavor} unexpected failure diagnostic: {stderr!r}")
    return prefix + sep, (m[2].decode("ascii"), int(m[1]))


def read_exact(pipe, expected):
    """Bound reads even if a regression stops flushing or writes half a marker."""
    deadline = time.monotonic() + TIMEOUT
    data = b""
    with selectors.DefaultSelector() as sel:
        sel.register(pipe, selectors.EVENT_READ)
        while len(data) < len(expected):
            remaining = deadline - time.monotonic()
            if remaining <= 0 or not sel.select(remaining):
                raise AssertionError(f"timed out reading {expected!r} after {data!r}")
            part = os.read(pipe.fileno(), len(expected) - len(data))
            if not part:
                raise AssertionError(f"EOF reading {expected!r} after {data!r}")
            data += part
    if data != expected:
        raise AssertionError(f"expected {expected!r}, received {data!r}")
    return data


def run_signals(command, cwd):
    with subprocess.Popen(command, cwd=cwd, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                          stderr=subprocess.PIPE, bufsize=0) as proc:
        seen = b""
        try:
            for sig in (signal.SIGINT, signal.SIGTERM):
                # Handlers are installed before this flushed marker. Stdin remains
                # open so the program cannot pass read-line before delivery.
                seen += read_exact(proc.stdout, b"ready\n")
                proc.send_signal(sig)
                proc.stdin.write(b"\n")
                seen += read_exact(proc.stdout, b"pending\nclear\n")
            stdout, stderr = proc.communicate(timeout=TIMEOUT)
            return proc.returncode, seen + stdout, stderr
        finally:
            if proc.poll() is None:
                proc.kill()


def check_oracle(tmp, artifact, label, stdin, initial, signals, value, expected, requests, devices, directories):
    path = tmp / (label + ".json")
    scenario = {"entry": artifact.entry, "args": list(artifact.args), "stdin": list(stdin),
                "files": {p: list(data) for p, data in initial.items()}}
    scenario.update(devices or {})
    if signals:
        # In each round the child flushes a greeting, blocks in read-line, polls,
        # prints the result, polls again and prints again. Delivery occurs during
        # read-line, before the first poll on both real processes.
        scenario.update(stdin=[10, 10], signalsEnabled=True, signals=signals)
    path.write_text(json.dumps(scenario), encoding="utf-8")
    result = subprocess.run([ROOT / ".lake/build/bin/ioObserve", artifact.source, path],
                            capture_output=True, check=True, timeout=TIMEOUT)
    seen = json.loads(result.stdout)
    if requests is not None and seen["requests"] != requests:
        raise AssertionError(f"{label}: expected {requests}, saw {seen['requests']}")
    if directories is not None and seen["directories"] != directories:
        raise AssertionError(f"{label}: Lean directories {seen['directories']!r}, expected {directories!r}")
    status = seen["exit"]
    expected_value = None if status else value
    if seen["status"] not in ("ok", "error") or seen["value"] != expected_value:
        raise AssertionError(f"{label}: unexpected Lean result {seen!r}")
    cli_err = bytes(seen["cliStderr"])
    err, failure = normalized_error(cli_err, "Lean") if status else (cli_err, None)
    if err != bytes(seen["stderr"]):
        raise AssertionError(f"{label}: Lean stderr framing differs from the program stream")
    actual = (status, bytes(seen["cliStdout"]), err, failure,
              {p: bytes(data) for p, data in seen["files"].items()})
    if actual != expected:
        raise AssertionError(f"{label} Lean\nexpected {expected!r}\nreceived {actual!r}")


def cli_return(value, silent_unit):
    if value is None or (value == "unit" and silent_unit):
        return b""
    return (value + "\n").encode()


def check(tmp, label, artifact, stdin, initial, *, out=b"", err=b"", files=None,
          failure=None, signals=(), value="unit", silent_unit=True, requests=None, devices=None, directories=None, verified):
    expected = (int(failure is not None), out + cli_return(None if failure else value, silent_unit),
                err, failure, initial if files is None else files)
    if verified:
        check_oracle(tmp, artifact, label, stdin, initial, signals, value, expected, requests, devices, directories)
    interpreter_stderr = None
    for flavor, command in zip(("interpreter", "native"), artifact.commands):
        cwd = tmp / (label + "-" + flavor)
        cwd.mkdir()
        for directory in (devices or {}).get("directories", {}):
            (cwd / directory).mkdir(parents=True, exist_ok=True)
        for file, content in initial.items():
            path = cwd / file
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(content)
        if signals:
            status, stdout, stderr = run_signals(command, cwd)
        else:
            env = {**os.environ, **(devices or {}).get("environment", {})}
            p = subprocess.run(command, cwd=cwd, env=env, input=stdin, capture_output=True, timeout=TIMEOUT)
            status, stdout, stderr = p.returncode, p.stdout, p.stderr
        if interpreter_stderr is None:
            interpreter_stderr = stderr
        elif stderr != interpreter_stderr:
            raise AssertionError(f"{label}: raw stderr differs between interpreter and native\n"
                                 f"{interpreter_stderr!r}\n{stderr!r}")
        stderr, error = normalized_error(stderr, flavor) if status else (stderr, None)
        snapshot = {f.relative_to(cwd).as_posix(): f.read_bytes() for f in cwd.rglob("*") if f.is_file()}
        if directories is not None:
            dirs = [cwd, *(p for p in cwd.rglob("*") if p.is_dir())]
            actual_dirs = {d.relative_to(cwd).as_posix(): sorted(p.name for p in d.iterdir()) for d in dirs}
            if actual_dirs != directories:
                raise AssertionError(f"{label} {flavor}: directories {actual_dirs!r}, expected {directories!r}")
        actual = (status, stdout, stderr, error, snapshot)
        if actual != expected:
            raise AssertionError(f"{label} {flavor}\nexpected {expected!r}\nreceived {actual!r}")


def closed_stdout(tmp, artifact):
    expected = ("ready\nHostError: writing return value: " + os.strerror(errno.EPIPE)
                + f" (os error {errno.EPIPE})\n").encode()
    for flavor, command in zip(("interpreter", "native"), artifact.commands):
        cwd = tmp / ("closed-stdout-" + flavor)
        cwd.mkdir()
        read, write = os.pipe()
        os.close(read)
        with os.fdopen(write, "wb") as closed_pipe:
            reply = subprocess.run(command, cwd=cwd, stdin=subprocess.DEVNULL, stdout=closed_pipe,
                                   stderr=subprocess.PIPE, timeout=TIMEOUT)
        if (reply.returncode, reply.stderr) != (1, expected):
            raise AssertionError(f"{flavor}: incorrect closed stdout result: {reply.stderr!r}")
        if (cwd / "committed").read_bytes() != b"saved":
            raise AssertionError(f"{flavor}: failed return changed an earlier file write")


def failure_at(source, op):
    call = re.search(rb"\(" + re.escape(op.encode()) + rb"(?=[\s)])", source.encode())
    if call is None:
        raise AssertionError(f"fixture has no call to {op}")
    return op, call.start()


def scripting_io(emit, compare):
    child = b"""import os, sys
assert sys.stdin.buffer.read() == b''
assert sys.argv[1:] == ['$HOME; a b', '']
with open('made', 'wb') as out: out.write(b'child')
os.unlink('old')
sys.stdout.write('out')
sys.stderr.write('err')
sys.exit(7)
"""
    program = sys.executable
    argv = ["-I", "child.py", "$HOME; a b", ""]
    src = '''(def run () ((program String)) (Pair (List String) (Pair (List String) U32))
  (begin (let entries (List String) (list-dir "."))
         (let missing (Pair Bool (Pair String String)) (try-read-file "absent"))
         (drop (if (field missing 0) (print "unexpected success") (print "recovered")))
         (let bad-name (Pair Bool (Pair (Pair Bool String) String)) (try-env-get "="))
         (drop (if (field bad-name 0) (print "unexpected success") (eprint (field (field bad-name 1) 1))))
         (let empty (Pair Bool String) (env-get "RISP_SCRIPT_EMPTY"))
         (drop (if (field empty 0) (print (field empty 1)) (print "missing")))
         (let result (Pair Bool (Pair (Pair U32 (Pair String String)) String))
             (try-run-process program (list String "-I" "child.py" "$HOME; a b" "")))
         (let output (Pair U32 (Pair String String)) (field (field result 1) 0))
         (print (field (field output 1) 0))
         (eprint (field (field output 1) 1))
         (write-file "local" "ok")
         (pair entries (pair (list-dir ".") (field output 0)))))'''
    exe = emit("scripting_io", src, "run", args=(f'(string {json.dumps(program)})',))
    compare("scripting-io", exe, b"parent input", {"old": b"old", "child.py": child},
            out=b"recovered\n\nout\n", err=b"invalid environment variable name\nerr\n",
            files={"made": b"child", "child.py": child, "local": b"ok"},
            value=('(pair (list (string "child.py") (string "old")) '
                   '(pair (list (string "child.py") (string "local") (string "made")) (word 7)))'),
            requests=["list-dir", "read-file", "print", "env-get", "eprint", "env-get",
                      "print", "run-process", "print", "eprint", "write-file", "list-dir"],
            devices={"directories": {".": ["old", "child.py"]}, "environment": {"RISP_SCRIPT_EMPTY": ""},
                     "processes": [{"program": program, "args": argv, "status": 7, "stdout": "out",
                                    "stderr": "err", "files": {"made": list(b"child"), "old": None}}]})
    outcome = '''(def child-ok () ((program String) (argv (List String))) Bool
  (begin (let outcome (Pair Bool (Pair (Pair U32 (Pair String String)) String))
               (try-run-process program argv))
         (field outcome 0)))'''
    invalid = b"import sys\nopen('saved', 'wb').close()\nsys.stdout.buffer.write(bytes([255]))\n"
    for name, executable, args, initial, files in [
        ("child-invalid-text", program, ["-I", "bad.py"], {"bad.py": invalid},
         {"saved": b"", "bad.py": invalid}),
        ("child-missing", "./absent-program", [], {}, {}),
    ]:
        literal = "(list" + "".join(f" (string {json.dumps(a)})" for a in args) + ")"
        binary = emit(name, outcome, "child-ok", args=(f'(string {json.dumps(executable)})', literal))
        fixtures = [{"program": executable, "args": args, "error": "invalid UTF-8",
                     "files": {"saved": []}}] if initial else []
        compare(name, binary, b"", initial, files=files, value="(boolean #f)", requests=["run-process"],
                devices={"processes": fixtures})


def filesystem_io(emit, compare):
    # Invalid UTF-8 is valid file content for all these operations.
    raw = bytes([0, 255, 195, 10])
    source = '''(def run () () (List String)
      (begin (make-dir "stage/sub") (make-dir "stage/sub")
             (copy-file "incoming/raw.bin" "stage/sub/new.bin")
             (rename-path "stage" "ready")
             (remove-file "stale.bin") (make-dir "empty") (remove-dir "empty")
             (glob "." "**/*.bin")))'''
    run = emit("fs-operations", source, "run")
    initial = {"incoming/raw.bin": raw, "stale.bin": b"old"}
    compare("fs-operations", run, b"", initial,
            devices={"directories": {"incoming": ["raw.bin"]}},
            directories={".": ["incoming", "ready"], "incoming": ["raw.bin"],
                         "ready": ["sub"], "ready/sub": ["new.bin"]},
            files={"incoming/raw.bin": raw, "ready/sub/new.bin": raw},
            value='(list (string "incoming/raw.bin") (string "ready/sub/new.bin"))',
            requests=["make-dir", "make-dir", "copy-file", "rename-path", "remove-file",
                      "make-dir", "remove-dir", "glob"])

    attempts = [
        ("remove-dir", '"incoming"', "Unit"),
        ("copy-file", '"missing" "stale.bin"', "Unit"),
        ("rename-path", '"incoming" "incoming/sub"', "Unit"),
        ("make-dir", '"stale.bin/child"', "Unit"),
        ("remove-file", '"incoming"', "Unit"),
        ("glob", '"." "[broken"', "(List String)"),
    ]
    checks = [f'(let r{i} (Pair Bool (Pair {typ} String)) (try-{op} {args})) '
              f'(drop (expect-failure (field r{i} 0)))'
              for i, (op, args, typ) in enumerate(attempts)]
    failure_source = '''(def expect-failure () ((ok Bool)) Unit
      (if ok (print "unexpected success") (print "handled")))
    ''' + "(def run () () Unit (begin " + " ".join(checks) + " (unit)))"
    run = emit("fs-recovery", failure_source, "run")
    compare("fs-recovery", run, b"", initial, out=b"handled\n" * 6,
            directories={".": ["incoming", "stale.bin"], "incoming": ["raw.bin"]},
            devices={"directories": {"incoming": ["raw.bin"]}},
            requests=[item for op, _, _ in attempts for item in (op, "print")])

    stop = '''(def run () () Unit (begin (make-dir "kept") (copy-file "absent" "x")
                                         (remove-dir "kept")))'''
    compare("fs-stop", emit("fs-stop", stop, "run"), b"", {}, failure=failure_at(stop, "copy-file"),
            directories={".": ["kept"], "kept": []}, requests=["make-dir", "copy-file"])

    query = emit("fs-query", '(def run () () (List String) (glob "." (read-line)))', "run")
    entries = ["x.txt", "a/x.txt", "a/deep/雪.txt", "a/a0.txt", "a/a2.txt",
               "bracket[.txt", ".secret/top.txt", "a/.secret.txt", "u/🌍.txt", "u/ab.txt"]
    files = dict.fromkeys(entries, b"x")
    tree = {".": [".secret", "a", "bracket[.txt", "u", "x.txt"], ".secret": ["top.txt"],
            "a": [".secret.txt", "a0.txt", "a2.txt", "deep", "x.txt"], "a/deep": ["雪.txt"],
            "u": ["ab.txt", "🌍.txt"]}
    for index, (pattern, matches) in enumerate([
        ("./**/**/x.txt", ["a/x.txt", "x.txt"]),
        ("**/?.txt", ["a/deep/雪.txt", "a/x.txt", "u/🌍.txt", "x.txt"]),
        ("a/a[!1-9].txt", ["a/a0.txt"]),
        ("**/.secret/*.txt", [".secret/top.txt"]),
        ("**/.secret.txt", ["a/.secret.txt"]),
        ("bracket[[].txt", ["bracket[.txt"]),
        ("a/*", ["a/a0.txt", "a/a2.txt", "a/deep", "a/x.txt"]),
        ("missing/*.dat", []),
    ]):
        items = "".join(" (string " + json.dumps(p, ensure_ascii=False) + ")" for p in matches)
        compare(f"fs-query-{index}", query, (pattern + "\n").encode(), files,
                value="(list" + items + ")", devices={"directories": tree},
                directories=tree, requests=["read-line", "glob"])


def partial_filesystem_faults(tmp):
    script = tmp / "fs-prefixes.risp"
    script.write_text('''(def run () () Unit
      (begin (drop (try-copy-file "source" "copy"))
             (drop (try-make-dir "first/second/third"))
             (print "continued")))''')
    scenario = tmp / "fs-prefixes.json"
    scenario.write_text(json.dumps({
        "entry": "run", "files": {"source": [0, 255, 233], "copy": [1, 2, 3, 4]},
        "faults": [{"at": 0, "kind": "writePrefix", "count": 2, "message": "disk full"},
                   {"at": 1, "kind": "mkdirPrefix", "components": 2, "message": "permission denied"}],
    }))
    p = subprocess.run([ROOT / ".lake/build/bin/ioObserve", script, scenario],
                       check=True, capture_output=True, timeout=TIMEOUT)
    result = json.loads(p.stdout)
    assert result["files"] == {"source": [0, 255, 233], "copy": [0, 255]}, result
    assert result["directories"] == {".": ["copy", "first", "source"],
                                     "first": ["second"], "first/second": []}, result
    assert result["requests"] == ["copy-file", "make-dir", "print"], result
    assert result["exit"] == 0 and bytes(result["cliStdout"]) == b"continued\n", result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verified", action="store_true", help="check each Rust wrapper and Lean host prediction")
    verified = parser.parse_args().verified
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        emit = partial(build, tmp, verified=verified)
        compare = partial(check, tmp, verified=verified)
        if verified:
            partial_filesystem_faults(tmp)
        filesystem_io(emit, compare)
        scripting_io(emit, compare)
        cmds = emit("order", ORDER, "run")
        seed = "héllo\x00🌊\r\n".encode()
        before = {"seed": seed, "out": b"old contents", "keep": b"\xff"}
        last = "替\r".encode()
        compare("nested", cmds, b"out\r\nseed\n" + last, before,
              out=seed + b"\n", err=last + b"\n", files={**before, "out": last})

        cmds = emit("fail", FAIL, "run")
        before = {"bad": b"a\xffb", "saved": b"old"}
        for name, stdin, op in [("absent", b"missing\n", "read-file"),
                                ("bad-file", b"bad\n", "read-file"),
                                ("bad-input", b"\xff\n", "read-line"),
                                ("eof", b"", "read-line")]:
            compare(name, cmds, stdin, before, out=b"committed\n", err=b"reading\n",
                  files={**before, "saved": "✓".encode()}, failure=failure_at(FAIL, op))

        echo = (ROOT / "examples/text-io.risp").read_text(encoding="utf-8")
        cmds = emit("echo", echo, "echo")
        compare("echo-empty", cmds, b"", {})
        compare("echo-lines", cmds, b"a\r\n\n\x00x\r", {}, out=b"a\n\n\x00x\r\n")
        compare("echo-failed", cmds, b"a\n\x80\n", {}, out=b"a\n",
              failure=failure_at(echo, "next-line"))

        text = '(def run () () String (begin (drop (print "read")) (read-line)))'
        cmds = emit("return_string", text, "run")
        compare("return-framing", cmds, b'hi"\t\r\n', {}, out=b"read\n", value=r'(string "hi\"\t")')

        callbacks = (ROOT / "examples/callback-io.risp").read_text(encoding="utf-8")
        data = "callback ✓".encode()
        for to_file in (False, True):
            key = "route_file" if to_file else "route_stdout"
            arg = "(boolean #t)" if to_file else "(boolean #f)"
            routed = emit(key, callbacks, "route", args=(arg,))
            before = {"saved.txt": b"previous", "keep": b"\x80"}
            compare(key, routed, data + b"\r\n", before,
                    out=b"" if to_file else data + b"\n",
                    files={**before, "saved.txt": data} if to_file else before)
        compare("callback-eof", routed, b"", before, failure=failure_at(callbacks, "read-line"))

        specialized = (ROOT / "examples/callback-rows.risp").read_text(encoding="utf-8")
        printer = emit("send_stdout", specialized, "send-stdout")
        writer = emit("send_file", specialized, "send-file")
        compare("instantiated-printer", printer, data + b"\n", before,
                out=data + b"\n", requests=["read-line", "print"])
        compare("instantiated-writer", writer, data + b"\n", before,
                files={**before, "saved.txt": data}, requests=["read-line", "write-file"])
        compare("instantiated-writer-eof", writer, b"", before,
                failure=failure_at(specialized, "read-line"), requests=["read-line"])

        factory = (ROOT / "examples/factory-io.risp").read_text(encoding="utf-8")
        prepare = emit("factory_prepare", factory, "prepare-only")
        run_factory = emit("factory_invoke", factory, "run")
        compare("factory-creation-only", prepare, b"\xff", before,
                err=b"opening\n", requests=["eprint"])
        compare("factory-and-callback", run_factory, data + b"\n", before, err=b"opening\n",
                files={**before, "saved.txt": data}, requests=["eprint", "read-line", "write-file"])
        compare("factory-operand-eof", run_factory, b"", before, err=b"opening\n",
                failure=failure_at(factory, "read-line"), requests=["eprint", "read-line"])

        path = "chosen 路径.txt"
        chosen = emit("captured_writer", factory, "save-line", args=(f'(string "{path}")',))
        before = {path: b"old", "saved.txt": b"untouched"}
        compare("capture-path", chosen, data + b"\n", before, err=b"opening\n",
                files={**before, path: data}, requests=["eprint", "read-line", "write-file"])
        compare("capture-operand-eof", chosen, b"", before, err=b"opening\n",
                failure=failure_at(factory, "read-line"), requests=["eprint", "read-line"])
        instances = factory + '''
(def discard () ((path String)) Unit (begin (drop (writer path)) (unit)))
(def apply () ((f (Fn (String) Unit)) (text String)) Unit (invoke f text))
(def run-captures () ((a String) (b String)) Unit
  (begin (let left (Fn (String) Unit) (writer a))
         (let right (Fn (String) Unit) (writer b))
         (drop (apply right "right"))
         (drop (invoke left "first"))
         (invoke left "last")))'''
        compare("discard-capturing-closure", emit("capture_discard", instances, "discard",
                args=(f'(string "{path}")',)), b"\xff", before,
                err=b"opening\n", requests=["eprint"])
        two = emit("two_writers", instances, "run-captures", args=('(string "a")', '(string "b")'))
        compare("distinct-closure-environments", two, b"", before, err=b"opening\nopening\n",
                files={**before, "a": b"last", "b": b"right"},
                requests=["eprint", "eprint", "write-file", "write-file", "write-file"])

        nested_capture = '''(def wrap () ((k (Fn (String) Unit)) (text String)) (Fn () (Fn () Unit))
  (lambda () (Fn () Unit) (lambda () Unit (invoke k text))))
(def run () () Unit
  (invoke (invoke (wrap (lambda ((s String)) Unit (eprint s)) (read-line)))))'''
        compare("nested-captured-callback", emit("nested_capture", nested_capture, "run"),
                data + b"\n", {}, err=data + b"\n", requests=["read-line", "eprint"])

        guarded = '''(def guarded () () (Fn () Unit)
          (begin (drop (read-file "ready")) (lambda () Unit (print "called"))))
        (def run () () Unit (invoke (guarded)))'''
        compare("factory-fails-before-return", emit("factory_guard", guarded, "run"), b"", {},
                failure=failure_at(guarded, "read-file"), requests=["read-file"])

        # The first input selects the callback. The next two inputs supply its
        # arguments. An operand error must leave the selected callback uncalled.
        indirect = '''(def pick () () (Fn (String String) Unit)
          (begin (eprint (read-line))
                 (lambda ((path String) (data String)) Unit (write-file path data))))
        (def run () () Unit (invoke (pick) (read-line) (read-file (read-line))))'''
        selected = emit("callee_first", indirect, "run")
        compare("computed-callee", selected, b"selected\nnew\nseed\n", {"seed": data},
                err=b"selected\n", files={"seed": data, "new": data})
        compare("callback-argument-error", selected, b"selected\nnew\nmissing\n", {},
                err=b"selected\n", failure=failure_at(indirect, "read-file"))

        # A pointer stored in a pair returns from a call, survives an indirect
        # recursive call and is invoked again once for each line, through EOF.
        loop = '''(def loop () ((emit (Fn (String) Unit))) Unit
          (begin (let line (Pair Bool String) (next-line))
                 (if (field line 0)
                     (begin (drop (invoke emit (field line 1))) (invoke (fn-val loop) emit))
                     (unit))))
        (def work () () (Pair Bool (Fn (String) Unit))
          (pair #t (lambda ((s String)) Unit (eprint s))))
        (def run () () Unit
          (begin (let job (Pair Bool (Fn (String) Unit)) (work))
                 (loop (field job 1))))'''
        repeated = emit("recursive_callback", loop, "run")
        compare("recursive-callback", repeated, b"a\n\nlast", {}, err=b"a\n\nlast\n")

        pure = '''(def apply () ((k (Fn (String) Unit))) Unit (invoke k "unused"))
        (def quiet () () Unit (apply (lambda ((s String)) Unit (unit))))'''
        compare("pure-callback", emit("pure", pure, "quiet"), b"", {}, silent_unit=False)
        mixed = pure + '\n(def unrelated () () Unit (eprint "different entry"))'
        compare("pure-callback-in-io-module", emit("mixed", mixed, "quiet"), b"", {},
                silent_unit=False)

        cmds = emit("no_probe", POLL, "poll")
        compare("disabled", cmds, b"", {}, failure=failure_at(POLL, "signal-pending"))
        if sys.platform in ("linux", "darwin"):
            frame = '(def run () () String (begin (write-file "committed" "saved") (eprint "ready") "return value"))'
            closed_stdout(tmp, emit("return_epipe", frame, "run"))
            # Callback selection consumes the signal once. The next call selects
            # stdout; the first selects the file-writing branch.
            dynamic_poll = ('''(def report () () (Fn () Unit)
              (if (signal-pending)
                  (lambda () Unit (begin (write-file "latched" "yes") (print "pending")))
                  (lambda () Unit (print "clear"))))
            (def poll () () Unit (invoke (report)))''' + POLL[POLL.index("(def round"):])
            cmds = emit("indirect_signals", dynamic_poll, "run", traps=True)
            compare("signal-callback", cmds, b"", {}, out=b"ready\npending\nclear\n" * 2,
                    files={"latched": b"yes"}, signals=[1, 8])
            cmds = emit("signals", POLL, "run", traps=True)
            compare("signal-delivery", cmds, b"", {}, out=b"ready\npending\nclear\n" * 2,
                  signals=[1, 7])
        else:
            print("Skipped synchronized POSIX signal delivery on this platform.")
    print("Interpreter and native I/O matched the expected streams, files and error locations.")


if __name__ == "__main__":
    main()
