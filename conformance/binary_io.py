"""Compare byte-buffer operations, native OS pipes and the formal binary I/O fragment."""
import argparse
import base64
import gzip
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
RISP = ROOT / "target/debug/risp"
CHECK = ROOT / ".lake/build/bin/ioCheck"
OBSERVE = ROOT / ".lake/build/bin/ioObserve"
SRC = ROOT / "conformance/binary-host.risp"
CHILD = ROOT / "conformance/binary-pipe-child.py"


def run(cmd, stdin=b"", code=0):
    p = subprocess.run(cmd, input=stdin, capture_output=True, timeout=30)
    assert p.returncode == code, (cmd[:4], p.returncode, p.stderr[-2000:])
    return p.stdout, p.stderr


def string(text):
    return "(string " + json.dumps(str(text), ensure_ascii=False) + ")"


def ports(items):
    return "(list" + "".join(" " + port for port in items) + ")"


def commands(*stages):
    return ports(ports(string(arg) for arg in stage) for stage in stages)


def rust(src, out, *, library=False):
    args = ["--crate-type=lib"] if library else []
    run([os.environ.get("RUSTC", "rustc"), "--edition=2024", "-Awarnings", *args, src, "-o", out])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verified", action="store_true")
    verified = parser.parse_args().verified
    with tempfile.TemporaryDirectory(prefix="risp-bytes-") as scratch:
        temp = Path(scratch)
        rs = temp / "compiled.rs"
        exe = temp / "compiled"
        input_file = temp / "input.bin"
        output_file = temp / "output.bin"
        marker = temp / "accepted"
        data = bytes(range(256)) * 8192
        input_file.write_bytes(data)
        twin = commands([sys.executable, CHILD, "announce", marker], [sys.executable, CHILD, "listen", marker])
        first_three = commands([sys.executable, CHILD, "early"])
        statuses = b"(list (word 7) (word 3))\n"

        def call(source, entry, args, check=None, stdin=b"", formal=True):
            call_args = [source, entry, *args]
            rs.write_bytes(run([RISP, "emit", *call_args])[0])
            if verified and formal:
                run([CHECK, "call", source, rs, entry, *args])
            rust(rs, exe)
            for cmd in [[RISP, "run", *call_args], [exe]]:
                output_file.unlink(missing_ok=True)
                marker.unlink(missing_ok=True)
                out, err = run(cmd, stdin)
                if check:
                    check(out, err)

        def streamed(out, err):
            assert (out, err) == (statuses, b"\xfe"), (out, err)
            assert output_file.read_bytes() == data and marker.exists()

        for entry in ["route", "memory-file"]:
            call(SRC, entry, [twin, string(input_file), string(output_file)], streamed)

        def exactly(want_out, want_err=b""):
            def check(out, err):
                assert (out, err) == (want_out, want_err), (out[:256], err)
            return check

        call(SRC, "route", [first_three, string(""), string("")],
             exactly(b"\x00\xff\x80(list (word 0))\n"), b"\x00\xff\x80surplus")
        call(SRC, "mixed", [first_three], exactly(b"\x00\xff\x80\x01", b"line\n"),
             b"\x00line\n\xff\x80\x01tail")
        def early_close(out, err):
            exactly(b"(list (word 0))\n")(out, err)
            assert output_file.read_bytes() == data[:3]

        call(SRC, "memory-file", [first_three, string(input_file), string(output_file)], early_close)
        one = " ".join(json.dumps(str(arg)) for arg in [sys.executable, CHILD, "one"])
        form = f'(run-pipeline (list (List String) (list String {one})) "" "")'
        assert run([RISP, "repl"], (form + "\nX:quit\n").encode()) == (b"X(list (word 0))\n", b"")
        call(SRC, "pump", [], exactly(b"\x00\xff\n\xf0", b"\x80"), b"\x00\xff\x80\n\xf0")
        call(SRC, "capture", [first_three, '(bytes "00fFA001")'],
             exactly(b'(pair (list (word 0)) (bytes "00ffa0"))\n'))
        value = "hello ; $name * '世界'"
        call(SRC, "capture", [commands([sys.executable, CHILD, "literal", value]), '(bytes "")'],
             exactly(f'(pair (list (word 0)) (bytes "{value.encode().hex()}"))\n'.encode()))

        def rejected(reason):
            def check(out, err):
                assert not err and out.startswith(b"(pair (boolean #f)") and reason in out, (out,err)
            return check

        call(SRC, "attempt", ["(list)", string(""), string("")], rejected(b"at least one"))
        call(SRC, "bad-argv", [], rejected(b"NUL"))
        # A sleeping first stage must be terminated when the next executable is missing.
        failed = commands([sys.executable, "-c", "import time; time.sleep(60)"], [temp / "missing"])
        call(SRC, "attempt", [failed, string(input_file), string(output_file)], rejected(b"stage 2"))
        alias = temp / "same"
        if os.name == "posix":
            os.link(input_file, alias)
            call(SRC, "attempt", [first_three, string(input_file), string(alias)], rejected(b"same file"))
            assert input_file.read_bytes() == data

        pure = temp / "pure.risp"
        pure.write_text("""
(def inspect () ((b Bytes)) (Pair I64 (Pair Bool (Pair U32 String)))
  (pair (bytes-len b) (bytes-at b +2)))
(def sub () ((b Bytes) (a I64) (z I64)) (Pair Bool (Pair Bytes String)) (bytes-slice b a z))
(def from-hex () ((s String)) (Pair Bool (Pair Bytes String)) (bytes-from-hex s))
(def to-utf () ((b Bytes)) (Pair Bool (Pair String String)) (bytes-to-utf8 b))
(def pack () ((xs (List U32))) (Pair Bool (Pair Bytes String)) (bytes-from-list xs))
(def combine () ((a Bytes) (s String)) (List U32) (bytes-to-list (bytes-concat a (bytes-from-utf8 s))))
(def as-hex () ((b Bytes)) String (bytes-to-hex b))
""")
        for entry, args, output in [
            ("inspect", ['(bytes "ff00ff")'], '(pair (i64 +3) (pair (boolean #t) (pair (word 255) (string ""))))'),
            ("sub", ['(bytes "ff00ff")', '(i64 +1)', '(i64 +3)'], '(pair (boolean #t) (pair (bytes "00ff") (string "")))'),
            ("sub", ['(bytes "ff")', '(i64 -1)', '(i64 +1)'], '(pair (boolean #f) (pair (bytes "") (string "invalid byte slice bounds")))'),
            ("from-hex", [string("FfAf")], '(pair (boolean #t) (pair (bytes "ffaf") (string "")))'),
            ("from-hex", [string("0z")], '(pair (boolean #f) (pair (bytes "") (string "invalid hexadecimal digit")))'),
            ("pack", ['(list (word 0) (word 255))'], '(pair (boolean #t) (pair (bytes "00ff") (string "")))'),
            ("pack", ['(list (word 256))'], '(pair (boolean #f) (pair (bytes "") (string "byte outside 0..255: 256")))'),
            ("combine", ['(bytes "ff")',string("é")], '(list (word 255) (word 195) (word 169))'),
            ("as-hex", ['(bytes "00fF")'], '(string "00ff")')
        ]:
            call(pure, entry, args, exactly((output+"\n").encode()), formal=False)
        call(pure, "to-utf", ['(bytes "ff80")'], rejected(b"utf-8"), formal=False)
        for source in [SRC, pure]:
            rs.write_bytes(run([RISP, "metadata", source])[0])
            rust(rs, temp / "lib.rlib", library=True)
        src = ROOT / "examples/binary-pipeline.risp"
        rs.write_bytes(run([RISP, "emit-script", src])[0])
        rust(rs, exe)
        if shutil.which("gzip") and shutil.which("base64"):
            for cmd in [[RISP, src, input_file, output_file], [exe, input_file, output_file]]:
                output_file.unlink(missing_ok=True)
                assert run(cmd) == (b"", b"")
                assert gzip.decompress(base64.b64decode(output_file.read_bytes())) == data

        if verified:
            for entry, expected in [("copy", "(read-file-bytes write-file-bytes)"),
                                    ("route", "(run-pipeline)"),
                                    ("memory-file", "(read-file-bytes write-file-bytes pipeline-bytes)")]:
                row = run([RISP, "effects", SRC, entry])[0].decode().strip()
                assert row == expected and run([CHECK, "row", SRC, entry,row])[0].strip() == b"verified"
            scenario = temp / "scenario.json"
            scenario.write_text(json.dumps({"entry":"pump","stdin":[0,255,128,10,240]}))
            report = json.loads(run([OBSERVE,SRC,scenario])[0])
            assert report["stdout"] == [0,255,10,240] and report["stderr"] == [128]
            assert report["stdin"] == [] and report["status"] == "ok"
            scenario.write_text(json.dumps({"entry":"pump","stdin":[0,255,128,10,240],
                                            "stdinChunks":[1,1,1]}))
            report = json.loads(run([OBSERVE,SRC,scenario])[0])
            assert report["stdout"] == [0,128,10,240] and report["stderr"] == [255]
            assert report["stdin"] == []
            stage = [str(sys.executable),str(CHILD),"early"]
            scenario.write_text(json.dumps({"entry":"capture","args":[first_three,'(bytes "00ffa001")'],
                "pipelines":[{"commands":[stage],"inputBytes":[0,255,160,1],"statuses":[0],
                              "outputBytes":[0,255,160]}]}))
            report = json.loads(run([OBSERVE,SRC,scenario])[0])
            assert report["cliStdout"] == list(b'(pair (list (word 0)) (bytes "00ffa0"))\n')

            scenario.write_text(json.dumps({"entry":"bad-argv"}))
            report = json.loads(run([OBSERVE,SRC,scenario])[0])
            assert "NUL in pipeline argv" in report["value"]
            # A later spawn can fail after earlier stages have already changed files and streams.
            partial = {"commands":[stage],"error":"stage two failed","stdinConsumed":1,
                       "stdout":[255],"stderr":[128],"files":{"partial":[0,254]}}
            request = {"entry":"attempt","args":[first_three,string(""),string("")],"stdin":[97,98],
                       "pipelines":[partial]}
            scenario.write_text(json.dumps(request))
            report = json.loads(run([OBSERVE,SRC,scenario])[0])
            assert report["status"] == "ok" and "stage two failed" in report["value"]
            assert (report["stdin"],report["stdout"],report["stderr"],report["files"]) == (
                [98], [255], [128], {"partial":[0,254]})
            partial.pop("error")
            partial["statuses"] = []  # A successful reply needs one status per stage.
            scenario.write_text(json.dumps(request))
            report = json.loads(run([OBSERVE,SRC,scenario])[0])
            assert "pipeline status count mismatch" in report["value"]

            scenario.write_text(json.dumps({"entry":"save","args":[string("file"),'(bytes "ff8000")'],
                "faults":[{"at":0,"kind":"writePrefix","count":2,"message":"partial write"}]}))
            report = json.loads(run([OBSERVE,SRC,scenario])[0])
            assert report["files"]["file"] == [255,128] and report["status"] == "error"
    print("Binary data, pipe concurrency, per-stage statuses, cleanup and native equivalence passed.")


if __name__ == "__main__":
    main()
