"""Check entire native I/O modules and entry wrappers against the Lean renderer."""
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parent.parent
RISP = ROOT / "target/debug/risp"
CHECK = ROOT / ".lake/build/bin/ioCheck"


def output(*args):
    return subprocess.run(args, check=True, capture_output=True).stdout


def check_field_moves(scratch):
    # A move on either branch reaches the continuation. A copied Bool and
    # a String in an untouched sibling field remain usable.
    path = scratch / "field-moves.risp"
    left = "(field p 0)"
    right = "(field p 1)"
    cases = [
        (f"(begin (print {left}) (print {right}))", True),
        (f"(begin (print {left}) (drop p) (unit))", False),
        (f"(begin (drop p) (print {right}))", False),
        (f"(begin (drop (if b (print {left}) (unit))) (print {left}))", False),
        (f"(begin (drop (if b (print {left}) (unit))) (print {right}))", True),
        (f"(if b (print {left}) (print {left}))", True),
        (f"(begin (drop b) (if b (print {left}) (print {right})))", True),
        (f'(begin (drop (begin (let p String "local") (print p))) (print {left}))', True),
        (f'(begin (drop (string-contains {left} {left})) (print {left}))', True),
        (f'(begin (print {left}) (drop (string-contains {left} "")) (unit))', False),
    ]
    for body, accepted in cases:
        path.write_text(f"(def test () ((b Bool) (p (Pair String String))) Unit {body})")
        for command in ([RISP, "check", path], [CHECK, "effects", path, "test"]):
            result = subprocess.run(command, capture_output=True)
            if (result.returncode == 0) != accepted:
                raise AssertionError(f"unexpected field ownership result for {body}: {result}")


def reject(command, reason=None):
    result = subprocess.run(command, capture_output=True)
    if not result.returncode or (reason is not None and reason not in result.stderr):
        raise AssertionError(f"unexpected acceptance or diagnostic: {command!r} {result!r}")


def check_script_wrappers(tmp, log_filter):
    pair = tmp / "argv.risp"
    pair.write_text('#!/path/with/é/risp\n(def main () ((a String) (b String)) Unit (begin (print a) (eprint b)))')
    vector = tmp / "vector.risp"
    vector.write_text('(def main () ((argv (List String))) Unit (begin (drop argv) (unit)))')
    status = tmp / "status.risp"
    status.write_text('(def main () () U32 (begin (eprint "status") 258))')
    rs = tmp / "script.rs"
    for src in (pair, vector, log_filter, status):
        text = output(RISP, "emit-script", src)
        rs.write_bytes(text)
        assert output(CHECK, "script", src, rs) == b"verified\n"
        # A different argument offset changes every runtime invocation.
        assert text.count(b"args_os().skip(1)") == 1
        rs.write_bytes(text.replace(b"args_os().skip(1)", b"args_os().skip(0)"))
        reject([CHECK, "script", src, rs], b"differs")
    rs.write_bytes(output(RISP, "emit-script", pair))
    exe = tmp / "script"
    output("rustc", "--edition=2021", rs, "-o", exe)
    for args, code, stdout, stderr in [
        (["", "β (raw)"], 0, b"\n", "β (raw)\n".encode()),
        (["one"], 1, b"", b"InterfaceError at byte 0: main expects 2 arguments, got 1\n"),
        ([b"\xff", b"two"], 1, b"", b"InterfaceError: arguments must be UTF-8\n"),
    ]:
        for cli in ([RISP, pair, *args], [exe, *args]):
            proc = subprocess.run(cli, capture_output=True)
            assert (proc.returncode, proc.stdout, proc.stderr) == (code, stdout, stderr)
    rs.write_bytes(output(RISP, "emit-script", status))
    output("rustc", "--edition=2021", rs, "-o", exe)
    for cli in ([RISP, status], [exe]):
        proc = subprocess.run(cli, capture_output=True)
        assert (proc.returncode, proc.stdout, proc.stderr) == (2, b"", b"status\n")
    return 4


def check_rows(src, expected):
    for entry, row in expected.items():
        for engine in (RISP, CHECK):
            actual = output(engine, "effects", src, entry).decode().strip()
            if actual != row:
                raise AssertionError(f"{engine.name} {entry}: {actual}, expected {row}")
        assert output(CHECK, "row", src, entry, row) == b"verified\n"
    return len(expected)


def check_stages(src, expected):
    for (name, stage), row in expected.items():
        args = [src, name, "--stage", str(stage)]
        for engine in (RISP, CHECK):
            actual = output(engine, "effects", *args).decode().strip()
            if actual != row:
                raise AssertionError(f"{engine.name} {name} stage {stage}: {actual}, expected {row}")
        assert output(CHECK, "row", *args, row) == b"verified\n"
    return len(expected)


def check_factory_rows(tmp, example):
    rows = check_stages(example, {
        ("acquire", 0): "((row 0))", ("acquire", 1): "((row 0 1))",
        ("writer", 0): "(eprint)", ("writer", 1): "(write-file)",
        ("prepare-only", 0): "(eprint)", ("run", 0): "(eprint read-line write-file)",
    })
    # Repeated invocation shifts one row at a time. Passing callbacks through
    # pairs, a recursive call or an immutable local must preserve those rows.
    src = tmp / "three-stages.risp"
    src.write_text('''(def leaf () () Unit (print "done"))
(def middle () () (Fn () Unit) (begin (write-file "setup" "ok") (fn-val leaf)))
(def outer () () (Fn () (Fn () Unit)) (begin (eprint "opening") (fn-val middle)))
(def relay () ((make (Fn () (Fn () (Fn () Unit))))) (Fn () (Fn () Unit)) (invoke make))
(def choose () ((again Bool) (make (Fn () (Fn () (Fn () Unit))))) (Fn () (Fn () Unit))
  (if again (choose #f make) (relay make)))
(def named () () (Fn () (Fn () Unit)) (choose #t (fn-val outer)))
(def local () () Unit
  (begin (let f (Fn () (Fn () (Fn () Unit))) (fn-val outer))
         (invoke (invoke (invoke f)))))
(def in-pair () ((p (Pair Bool (Fn () (Fn () (Fn () Unit)))))) (Fn () Unit)
  (invoke (invoke (field p 1))))
(def chain () ((make (Fn () (Fn () (Fn () Unit))))) Unit (invoke (invoke (relay make))))
(def alternative () () (Fn () Unit) (fn-val leaf))
(def select-middle () ((b Bool)) (Fn () (Fn () Unit))
  (if b (fn-val middle) (fn-val alternative)))
(def delayed () ((b Bool)) (Fn () Unit) (invoke (select-middle b)))
''', encoding="utf-8")
    rows += check_stages(src, {
        ("outer", 0): "(eprint)", ("outer", 1): "(write-file)", ("outer", 2): "(print)",
        ("relay", 0): "((row 0))", ("relay", 1): "((row 0 1))", ("relay", 2): "((row 0 2))",
        ("choose", 0): "((row 1))", ("choose", 1): "((row 1 1))", ("choose", 2): "((row 1 2))",
        ("named", 0): "(eprint)", ("named", 1): "(write-file)", ("named", 2): "(print)",
        ("in-pair", 0): "((row 0) (row 0 1))", ("in-pair", 1): "((row 0 2))",
        ("chain", 0): "((row 0) (row 0 1) (row 0 2))", ("local", 0): "(print eprint write-file)",
        ("select-middle", 0): "()", ("select-middle", 1): "(write-file)", ("select-middle", 2): "(print)",
        ("delayed", 0): "(write-file)", ("delayed", 1): "(print)",
    })
    for stage, wrong in [("0", "((row 0 1))"), ("1", "((row 0))"), ("1", "()"),
                         ("1", "((row 1 1))"), ("1", "((row 0 1) (row 0 1))"),
                         ("1", "((row 0 99))"), ("1", "((row 0 -1))")]:
        reject([CHECK, "row", example, "acquire", "--stage", stage, wrong])
    assert output(CHECK, "row", example, "acquire", "--stage", "1",
                  "(print (row 0 1))") == b"verified\n"
    for name, k in [("acquire", "2"), ("run", "1"), ("writer", "-1"), ("writer", "1x")]:
        for engine in (RISP, CHECK):
            reject([engine, "effects", example, name, "--stage", k])
        reject([CHECK, "row", example, name, "--stage", k, "()"])
    return rows


def check_polymorphic_rows(scratch):
    src = scratch / "polymorphic.risp"
    src.write_text('''(def say () ((s String)) Unit (print s))
(def save () ((s String)) Unit (write-file "seen" s))
(def ignore () ((s String)) Unit (unit))
(def through-pointer () ((s String)) Unit (invoke (fn-val say) s))
(def through-two () ((s String)) Unit (invoke (fn-val through-pointer) s))
(def send () ((f (Fn (String) Unit))) Unit (invoke f (read-line)))
(def relay () ((n Bool) (f (Fn (String) Unit))) Unit
  (if n (send f) (again #t f)))
(def again () ((n Bool) (f (Fn (String) Unit))) Unit (relay n f))
(def both () ((f (Fn (String) Unit)) (unused Bool) (g (Fn (String) Unit))) Unit
  (begin (drop (send g)) (relay #t f)))
(def reorder () ((g (Fn (String) Unit)) (f (Fn (String) Unit))) Unit
  (both f #f g))
(def first-of-two () ((left (Fn (String) Unit)) (right (Fn (String) Unit))) Unit (send left))
(def use-second () ((left (Fn (String) Unit)) (right (Fn (String) Unit))) Unit
  (first-of-two right left))
(def second-is-printer () () Unit (use-second (fn-val save) (fn-val say)))
(def twice () ((f (Fn (String) Unit))) Unit (both f #f f))
(def named-send () ((f (Fn (String) Unit))) Unit (invoke (fn-val send) f))
(def indirect-printer () () Unit (named-send (fn-val say)))
(def indirect-writer () () Unit (invoke (fn-val send) (fn-val save)))
(def lifted-apply () ((f (Fn (String) Unit))) Unit
  (invoke (lambda ((g (Fn (String) Unit))) Unit (send g)) f))
(def chosen () ((b Bool) (f (Fn (String) Unit)) (g (Fn (String) Unit))) (Fn (String) Unit)
  (if b f g))
(def use-chosen () ((b Bool) (f (Fn (String) Unit)) (g (Fn (String) Unit))) Unit
  (send (chosen b f g)))
(def in-pair () ((p (Pair Bool (Fn (String) Unit)))) Unit (send (field p 1)))
(def no-call () ((f (Fn (String) Unit))) Unit (unit))
(def make () () (Fn (String) Unit) (begin (eprint "making") (fn-val save)))
(def eager () () Unit (no-call (make)))
(def quiet () () Unit (relay #f (fn-val ignore)))
(def stdout () () Unit (relay #f (fn-val through-two)))
(def file () () Unit (relay #f (fn-val save)))
(def select () ((b Bool)) Unit (use-chosen b (fn-val say) (fn-val save)))
(def pair-stdout () () Unit (in-pair (pair #t (fn-val say))))
(def mixed () () Unit (reorder (fn-val save) (fn-val say)))
''', encoding="utf-8")
    expected = {
        "send": "(read-line (row 0))",
        "relay": "(read-line (row 1))",
        "again": "(read-line (row 1))",
        "both": "(read-line (row 0) (row 2))",
        "reorder": "(read-line (row 0) (row 1))",
        "first-of-two": "(read-line (row 0))",
        "use-second": "(read-line (row 1))",
        "second-is-printer": "(print read-line)",
        "twice": "(read-line (row 0))",
        "named-send": "(read-line (row 0))",
        "indirect-printer": "(print read-line)",
        "indirect-writer": "(read-line write-file)",
        "lifted-apply": "(read-line (row 0))",
        "chosen": "()",
        "use-chosen": "(read-line (row 1) (row 2))",
        "in-pair": "(read-line (row 0))",
        "eager": "(eprint)",
        "quiet": "(read-line)",
        "through-two": "(print)",
        "stdout": "(print read-line)",
        "file": "(read-line write-file)",
        "select": "(print read-line write-file)",
        "pair-stdout": "(print read-line)",
        "mixed": "(print read-line write-file)",
    }
    for claim in ["(read-line)", "((row 0))", "(read-line (row 1))",
                  "(read-line (row 0) (row 0))", "(read-line (row))",
                  "(read-line (row -1))", "(read-line (row 0 0))", "(read-line (rho 0))"]:
        reject([CHECK, "row", src, "send", claim])
    reject([CHECK, "row", src, "both", "(read-line (row 0) (row 1))"])
    assert output(CHECK, "row", src, "both", "((row 2) print (row 0) read-line)") == b"verified\n"
    previous = "(print eprint read-line next-line read-file write-file signal-pending list-dir env-get run-process)"
    reject([CHECK, "row", src, "send", previous])
    old = previous[:-1] + " copy-file rename-path remove-file make-dir remove-dir glob)"
    reject([CHECK, "row", src, "send", old])
    binary = old[:-1] + " read-file-bytes write-file-bytes read-stdin-bytes write-stdout-bytes write-stderr-bytes run-pipeline pipeline-bytes)"
    reject([CHECK, "row", src, "send", binary])
    full = binary[:-1] + " file-info unix-time sleep-ms append-file temp-file run-process-with path-within replace-copy)"
    assert output(CHECK, "row", src, "send", full) == b"verified\n"
    return check_rows(src, expected)


def check_capture_rows(scratch, writer):
    rows = check_stages(writer, {
        ("save-line", 0): "(eprint read-line write-file)",
    })
    reject([CHECK, "row", writer, "writer", "()"])
    reject([CHECK, "row", writer, "writer", "--stage", "1", "(eprint)"])

    src = scratch / "captured-callback.risp"
    src.write_text('''(def later () ((cb (Fn (String) Unit)) (text String)) (Fn () Unit)
  (lambda () Unit (invoke cb text)))
(def save () ((text String)) Unit (write-file "kept" text))
(def bound-save () () (Fn () Unit) (later (fn-val save) "captured"))
(def run () () Unit (invoke (bound-save)))
(def nested () ((path String)) (Fn () (Fn (String) Unit))
  (lambda () (Fn (String) Unit)
    (lambda ((text String)) Unit (write-file path text))))
''', encoding="utf-8")
    rows += check_stages(src, {
        ("later", 0): "()", ("later", 1): "((row 0))",
        ("bound-save", 0): "()", ("bound-save", 1): "(write-file)", ("run", 0): "(write-file)",
        ("nested", 0): "()", ("nested", 1): "()", ("nested", 2): "(write-file)",
    })
    reject([CHECK, "row", src, "later", "--stage", "1", "()"])
    return rows, src


def check_row_graph(scratch):
    # A pointer to probe occurs only in a separate selector. The cycle
    # through the literal retry pointer has a known callee.
    src = scratch / "callback-graph.risp"
    src.write_text('''(def put () ((s String)) Unit (write-file "sink" s))
(def probe () () Bool (signal-pending))
(def constant () () Bool #t)
(def parked () () (Fn () Bool) (if #t (fn-val constant) (fn-val probe)))
(def unused () () String (read-file "isolated"))
(def send () ((again Bool) (s String)) Unit
  (if again (invoke (fn-val retry) s) (print s)))
(def retry () ((s String)) Unit (send #f s))
(def choose () ((again Bool)) (Pair Bool (Fn (String) Unit))
  (if again (other #f) (pair #t (fn-val retry))))
(def other () ((again Bool)) (Pair Bool (Fn (String) Unit))
  (begin (eprint "selection")
         (if again (choose #f) (pair #f (fn-val put)))))
(def dispatch () ((again Bool)) Unit
  (begin (let p (Pair Bool (Fn (String) Unit)) (choose again))
         (invoke (field p 1) (read-line))))
''', encoding="utf-8")
    expected = {
        "put": "(write-file)",
        "probe": "(signal-pending)",
        "constant": "()",
        "parked": "()",
        "unused": "(read-file)",
        "send": "(print)",
        "retry": "(print)",
        "choose": "(eprint)",
        "other": "(eprint)",
        "dispatch": "(print eprint read-line write-file)",
    }
    return check_rows(src, expected)


def check_callback_boundaries(tmp, src):
    rust = tmp / "checked-module.rs"
    rust.write_bytes(output(RISP, "emit", src))
    # Internal functions, including pairs carrying pointers, cannot cross the CLI.
    for name, args, reason in [
        ("make-handler", [], b"not portable"),
        ("wrapped", [], b"not portable"),
        ("apply", ['(fn-val run)'], b"portable"),
        ("#lambda2", [], b"entry"),
    ]:
        reject([RISP, "emit", src, name, *args])
        reject([CHECK, "call", src, rust, name, *args], reason)
        scenario = tmp / "entry.json"
        scenario.write_text(json.dumps({"entry": name, "args": args}))
        reject([ROOT / ".lake/build/bin/ioObserve", src, scenario], reason)

    for body in [
        '(lambda () String unknown)',
        '(begin (drop (lambda () String text)) (print text))',  # constructing it moves text
        '(fn-val missing)',
        '(invoke (fn-val action) "arg" "extra")',
        '(invoke (fn-val action) #f)',
        '(invoke (action "ok"))',   # has the right type of argument, wrong callee type
        '(if #t (fn-val action) (lambda () Unit (unit)))',
    ]:
        bad_src = tmp / "invalid.risp"
        bad_src.write_text('(def action () ((s String)) Unit (print s))\n'
                           f'(def bad () ((text String)) Unit (begin (drop {body}) (unit)))')
        reject([RISP, "check", bad_src])
        reject([CHECK, "effects", bad_src, "bad"])


def check_signed_maps(scratch, unit, artifact, corrupt):
    src = scratch / "signed-map.risp"
    src.write_text("""
(def minimum () () I64 -9223372036854775808i64)
(def maximum () () I64 +9223372036854775807)
(def inspect () ((n I64) (env (Map String))) (Pair I64 (Map String)) (pair n env))
(def empty-env () () (Map String) (map-empty String))
(def info () ((path String)) (Pair String (Pair I64 I64)) (file-info path))
(def child () ((exe String) (argv (List String)) (cwd String) (env (Map String)) (ms U32))
  (Pair U32 (Pair String String)) (run-process-with exe argv cwd env ms))
""", encoding="utf-8")
    artifact(src)
    env = '(map ((string "é") (string "last")) ((string "A") (string "first")))'
    call = ("inspect", "(i64 9223372036854775807)", env)
    text = artifact(src, *call)
    exe = scratch / "signed-map"
    output("rustc", "--edition=2021", unit, "-o", exe)
    expected = '(pair (i64 +9223372036854775807) (map ((string "A") (string "first")) ((string "é") (string "last"))))\n'.encode()
    assert output(RISP, "run", src, *call) == output(exe) == expected
    corrupt(src, call, text, b"let h0 = 9223372036854775807i64;", b"let h0 = -1i64;")
    artifact(src, "inspect", "(i64 -9223372036854775808)", "(map)")
    for n, m in [
        ("(i64 +9223372036854775808)", env), ("(i64 -9223372036854775809)", env),
        ("(i64 42i64)", env), ("(i64 +1)", '(map ((string "A") (string "x")) ((string "A") (string "y")))'),
    ]:
        reject([RISP, "emit", src, "inspect", n, m])
        # The portable argument must be rejected before the artifact comparison.
        result = subprocess.run([CHECK, "call", src, unit, "inspect", n, m], capture_output=True)
        assert result.returncode == 1 and b"differs" not in result.stderr
    hidden = scratch / "internal-number.risp"
    hidden.write_text("(def ignored () () Unit (begin (drop +3) (unit)))")
    artifact(hidden, "ignored")
    for spelling in ["+9223372036854775808", "-9223372036854775809i64", "9223372036854775807"]:
        hidden.write_text(f"(def bad () () I64 {spelling})")
        reject([RISP, "check", hidden])
        reject([CHECK, "effects", hidden, "bad"])


def main():
    with TemporaryDirectory() as tmp:
        scratch = Path(tmp)
        unit = scratch / "artifact.rs"
        seen = 0
        bad = 0
        rows = check_polymorphic_rows(scratch) + check_row_graph(scratch)

        def artifact(src, *call):
            nonlocal seen
            mode = "call" if call else "module"
            text = output(RISP, "emit", src, *call)
            unit.write_bytes(text)
            if output(CHECK, mode, src, unit, *call) != b"verified\n":
                raise AssertionError(f"unexpected checker output for {src} {call}")
            seen += 1
            return text

        def corrupt(src, call, text, before, after):
            nonlocal bad
            if text.count(before) != 1:
                raise AssertionError(f"ambiguous mutation {before!r}")
            unit.write_bytes(text.replace(before, after))
            mode = "call" if call else "module"
            result = subprocess.run([CHECK, mode, src, unit, *call], capture_output=True)
            if result.returncode != 1 or b"differs" not in result.stderr:
                raise AssertionError(f"mutation passed or failed for wrong reason: {result}")
            bad += 1

        check_signed_maps(scratch, unit, artifact, corrupt)
        catches = scratch / "recoverable.risp"
        fs_operations = [
            ("copy-file", '"in" "dest"', "Unit"), ("rename-path", '"old" "new"', "Unit"),
            ("remove-file", '"old"', "Unit"), ("make-dir", '"empty"', "Unit"),
            ("remove-dir", '"empty"', "Unit"), ("glob", '"." "**/*.txt"', "(List String)"),
        ]
        operations = [
            ("print", '"text"', "Unit"), ("eprint", '"text"', "Unit"),
            ("read-line", "", "String"), ("next-line", "", "(Pair Bool String)"),
            ("read-file", '"in"', "String"), ("write-file", '"out" "saved"', "Unit"),
            ("signal-pending", "", "Bool"), ("list-dir", '"."', "(List String)"),
            ("env-get", '"RISP_TEST"', "(Pair Bool String)"),
            ("run-process", '"" (list String)', "(Pair U32 (Pair String String))"),
        ] + fs_operations
        catches.write_text("\n".join(
            f"(def catch-{op} () () (Pair Bool (Pair {ty} String)) (try-{op} {args}))"
            for op, args, ty in operations), encoding="utf-8")
        catch_module = artifact(catches)
        corrupt(catches, (), catch_module, b"Ok(value) => (true,", b"Ok(value) => (false,")
        for op, _, _ in operations:
            fn = f"catch-{op}"
            artifact(catches, fn)
            rows += check_rows(catches, {fn: f"({op})"})
            reject([CHECK, "row", catches, fn, "()"])

        fs = scratch / "filesystem.risp"
        ordinary = [f"(def test-{op} () () {ty} ({op} {args}))" for op, args, ty in fs_operations]
        fs.write_text("\n".join(ordinary) + """
(def prepare-copy () ((destination String)) (Fn (String) Unit)
  (begin (make-dir "archive")
         (lambda ((source String)) Unit (copy-file source destination))))
(def acquire-copy () ((factory (Fn (String) (Fn (String) Unit)))) (Fn (String) Unit)
  (invoke factory "archive/new"))
(def apply-copy () () Unit
  (invoke (acquire-copy (fn-val prepare-copy)) "in"))
(def sequence () () (List String)
  (begin (make-dir "work") (copy-file "in" "work/a") (rename-path "work/a" "work/b")
         (remove-file "work/b") (remove-dir "work") (glob (read-line) "*.txt")))
""", encoding="utf-8")
        artifact(fs)
        text = artifact(fs, "apply-copy")
        # Change the copy call in the closure, leaving the source and captured path intact.
        closure_offset = fs.read_bytes().index(b"(copy-file source destination)")
        line, = (line for line in text.splitlines() if f'"copy-file", {closure_offset})'.encode() in line)
        corrupt(fs, ("apply-copy",), text, line, line.replace(b"host.copy_file(", b"host.rename_path("))
        for op, _, _ in fs_operations:
            fn = f"test-{op}"
            artifact(fs, fn)
            rows += check_rows(fs, {fn: f"({op})"})
            reject([CHECK, "row", fs, fn, "()"])
        rows += check_stages(fs, {
            ("prepare-copy", 0): "(make-dir)", ("prepare-copy", 1): "(copy-file)",
            ("acquire-copy", 0): "((row 0))", ("acquire-copy", 1): "((row 0 1))",
            ("apply-copy", 0): "(copy-file make-dir)",
        })
        rows += check_rows(fs, {"sequence": "(read-line copy-file rename-path remove-file make-dir remove-dir glob)"})
        reject([CHECK, "row", fs, "prepare-copy", "--stage", "1", "(make-dir)"])

        extra = scratch / "ordering.risp"
        extra.write_text(r'''(def z-first () ((a String) (b String)) Unit
  (write-file a b))
(def pure () () Unit (unit))
(def nested () () Unit
  (z-first (read-line) (read-file (read-line))))
(def yes () ((p (Pair Bool String))) (Pair Bool String)
  (begin (let x Bool (field p 0))
         (if x (pair #f (field p 1)) (pair #t ""))))
(def unicode () () Unit
  (begin
    (print "\u{0}\u{7F}\u{80}\u{202e}\u{301}🦀é\n\r\t\"\\")
    (eprint "done")))
(def mutual-a () ((b Bool)) Unit (if b (mutual-b #f) (print "end")))
(def mutual-b () ((b Bool)) Unit (mutual-a b))
(def scalar () ((n U32) (s String)) String
  (if (is-zero (add n 1))
      (string-concat s s)
      (if (string-equal s (format-u32 n)) s "different")))
''', encoding="utf-8")
        examples = ROOT / "examples"
        nested = scratch / "nested-callbacks.risp"
        nested.write_text('''(def never-referenced () () Unit (eprint "outside"))
(def apply () ((k (Fn () (Fn (String) Unit)))) Unit
  (invoke (invoke k) "ok"))
(def make-handler () () (Fn () (Fn (String) Unit))
  (lambda () (Fn (String) Unit)
    (lambda ((s String)) Unit (write-file "nested" s))))
(def run () () Unit (apply (make-handler)))
(def wrapped () () (Pair Bool (Fn () (Fn (String) Unit))) (pair #t (make-handler)))
''', encoding="utf-8")
        callbacks = examples / "callback-io.risp"
        specialized = examples / "callback-rows.risp"
        factory = examples / "factory-io.risp"
        rows += check_factory_rows(scratch, factory)
        capture_rows, captured = check_capture_rows(scratch, factory)
        rows += capture_rows
        modules = [
            (callbacks, [("route", "(boolean #t)"), ("route", "(boolean #f)"), ("route-on-signal",)]),
            (specialized, [("send-stdout",), ("send-file",)]),
            (factory, [("prepare-only",), ("run",), ("save-line", '(string "chosen by caller.txt")')]),
            (captured, [("run",)]),
            (nested, [("run",)]),
            (examples / "hello-world.risp", [("hello",)]),
            (examples / "log-filter.risp", [("main",), ("scan", "(word 4294967295)")]),
            (examples / "text-io.risp", [
                ("echo",), ("warn", '(string "warning")'),
                ("save-line", '(string "test")'), ("show-file", '(string "test")'),
            ]),
            (examples / "interrupt.risp", [("interrupt",)]),
            (extra, [
                ("z-first", '(string "a")', '(string "b")'), ("pure",), ("nested",),
                ("yes", '(pair (boolean #t) (string "é"))'), ("unicode",),
                ("mutual-a", "(boolean #t)"), ("mutual-b", "(boolean #t)"),
                ("scalar", "(word 4294967295)", '(string "both")'),
            ]),
        ]
        for src, calls in modules:
            artifact(src)
            for call in calls:
                artifact(src, *call)
                expected = output(RISP, "effects", src, call[0])
                if output(CHECK, "effects", src, call[0]) != expected:
                    raise AssertionError(f"effect rows differ for {src} {call[0]}")
                rows += 1

        log_filter = examples / "log-filter.risp"
        script_count = check_script_wrappers(scratch, log_filter)
        seen += script_count
        bad += script_count
        log_call = ("scan", "(word 4294967295)")
        artifact(log_filter, *log_call)
        filter_exe = scratch / "log-filter"
        output("rustc", "--edition=2021", unit, "-o", filter_exe)
        data = "ok\nÉ ERROR\r\n\nERROR: done".encode()
        for command in ([RISP, "run", log_filter, *log_call], [filter_exe]):
            proc = subprocess.run(command, input=data, check=True, capture_output=True)
            assert proc.stdout == "É ERROR\nERROR: done\n".encode() and proc.stderr == b"1\n"

        # The row checker accepts the Rust analyzer's exact claim and valid
        # upper bounds, and rejects a missing callback effect independently.
        for src, name, expected in [
            (callbacks, "destination", b"()"), (callbacks, "send-line", b"(read-line (row 0))"),
            (callbacks, "route-on-signal", b"(print read-line write-file signal-pending)"),
            (nested, "apply", b"((row 0) (row 0 1))"),
            (nested, "make-handler", b"()"),
            (nested, "never-referenced", b"(eprint)"),
        ]:
            row = output(RISP, "effects", src, name).strip()
            if row != expected or output(CHECK, "effects", src, name).strip() != row:
                raise AssertionError((name, row, expected))
            assert output(CHECK, "row", src, name, row.decode()) == b"verified\n"
            rows += 1
        assert output(CHECK, "row", callbacks, "send-line", "(read-line print (row 0))") == b"verified\n"
        for candidate in ["()", "(print)", "(write-file typo)", "(write-file write-file)"]:
            reject([CHECK, "row", callbacks, "send-line", candidate])
        check_callback_boundaries(scratch, nested)

        callback_bytes = artifact(callbacks)
        corrupt(callbacks, (), callback_bytes, b"= g0; tmp1", b"= g2; tmp1")
        corrupt(callbacks, (), callback_bytes, b"(x0)(risp_io", b"(g0)(risp_io")
        nested_bytes = artifact(nested)
        corrupt(nested, (), nested_bytes, b"((x0)(host)?)", b"(g4)")
        captured_bytes = artifact(factory)
        # Both mutations still type-check as Rust and preserve the effect kinds.
        # One substitutes a fixed destination, the other swaps path and text.
        corrupt(factory, (), captured_bytes, b"let c0 = x0;", b'let c0 = String::from("fixed");')
        corrupt(factory, (), captured_bytes, b"(c0.clone(), a0, host)", b"(a0, c0.clone(), host)")
        unit.write_bytes(output(RISP, "emit", nested, "run"))
        exe = scratch / "nested-callbacks"
        output("rustc", "--edition=2021", unit, "-o", exe)
        proc = subprocess.run([exe], cwd=scratch, check=True, capture_output=True)
        assert (scratch / "nested").read_bytes() == b"ok" and not proc.stdout and not proc.stderr

        echo = examples / "text-io.risp"
        text = artifact(echo)
        for old, new in [
            (b"host.print(&tmp0)", b"host.eprint(&tmp0)"),
            (b"host.write_file(&tmp1, &tmp2)", b"host.write_file(&tmp2, &tmp1)"),
            (b"host.next_line()", b"host.read_line()"),
            (b"next = (); continue 'recur", b"break 'recur Ok(())"),
            (b'"read-file", 403', b'"read-file", 0'),
            (b'risp_io(host.read_line(), "read-line", 340)?', b'Ok(String::new())?'),
            (b'None => (false, String::new())', b'None => (true, String::new())'),
        ]:
            corrupt(echo, (), text, old, new)
        greeting = examples / "hello-world.risp"
        call = ("hello",)
        text = artifact(greeting, *call)
        for old, new in [
            (b'g0(host)?;', b'write_return(g0(host)?)?;'),
            (b'std::process::exit(1);', b'std::process::exit(0);'),
            (b'with_signal_probe(risp_signals::take_interrupt)', b'with_signal_probe(|| false)'),
        ]:
            corrupt(greeting, call, text, old, new)
        moved = scratch / "moved.risp"
        moved.write_text('(def twice () ((x String)) Unit (begin (print x) (eprint x)))')
        rejected = subprocess.run([CHECK, "module", moved, unit], capture_output=True)
        if rejected.returncode != 1 or b"moved place" not in rejected.stderr:
            raise AssertionError(f"expected the source ownership check to reject reuse: {rejected}")
        check_field_moves(scratch)
        # Compile and run the actual target containing the full Unicode regression,
        # including bidirectional and combining scalars and a NUL byte.
        artifact(extra, "unicode")
        binary = scratch / "unicode"
        output("rustc", "--edition=2021", unit, "-o", binary)
        proc = subprocess.run([binary], check=True, capture_output=True)
        assert proc.stdout == '\0\x7f\x80\u202e\u0301🦀é\n\r\t"\\\n'.encode()
        assert proc.stderr == b"done\n"
    print(f"Validated {seen} emitted I/O modules/wrappers, {rows} effect rows, "
          f"{bad} rejected mutations and Unicode native output.")


if __name__ == "__main__":
    main()
