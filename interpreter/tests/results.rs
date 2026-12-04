use risp_interpreter::{host, prepare, Type, Value};
use std::ffi::OsStr;
use std::fs;
use std::io::Write;
use std::path::Path;
use std::process::{Command, Output, Stdio};

const SOURCE: &str = r#"
(def print-line () ((s String)) Unit (print s))
(def run-callback () ((callback (Result (Fn (String) Unit)))) (Result Unit)
  (begin (let-ok emit callback) (ok (invoke emit "callback"))))
(def call-choice () ((r (Result (Fn (String) Unit)))) Unit
  (match-result r (ok f (invoke f "go")) (err message (eprint message))))
(def write-text () ((src String) (dst String)) (Result String)
  (begin
    (let-ok text (try-read-file src))
    (eprint "read")
    (let-ok saved (try-write-file dst (string-concat text "!")))
    (ok text)))
(def nested () () (Result U32)
  (begin (let inner (begin (let-ok x (err U32 "inner")) (ok x)))
         (match-result inner (ok n (ok n)) (err msg (begin (eprint msg) (ok 7))))))
(def main () ((src String) (dst String)) U32
  (begin (let-mut status 2)
         (let cb (ok (fn-val print-line)))
         (let result (write-text src dst))
         (match-result result
           (ok value (begin
             (let called (run-callback cb))
             (let count (nested))
             (assign-root status (match-result count (ok x x) (err e 3)))
             (print value)
             status))
           (err message (begin (eprint message) 1)))))
"#;

fn run<I, S>(program: impl AsRef<OsStr>, args: I) -> Output
where
    I: IntoIterator<Item = S>,
    S: AsRef<OsStr>,
{
    Command::new(program).args(args).output().unwrap()
}
fn success(output: Output) -> String {
    assert!(
        output.status.success(),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    String::from_utf8(output.stdout).unwrap()
}
fn build(rust: &Path, out: &Path, library: bool) {
    let mut cmd = Command::new(std::env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()));
    if library {
        cmd.arg("--crate-type=lib");
    }
    success(
        cmd.arg("--edition=2024")
            .arg("-Awarnings")
            .arg(rust)
            .arg("-o")
            .arg(out)
            .output()
            .unwrap(),
    );
}

#[test]
fn result_blocks_and_rows_match_standalone_execution() {
    let risp = Path::new(env!("CARGO_BIN_EXE_risp"));
    let dir = std::env::temp_dir().join(format!("risp-results-{}", std::process::id()));
    fs::create_dir_all(&dir).unwrap();
    let src = dir.join("program.risp");
    let input = dir.join("input");
    let dest = dir.join("saved");
    let rust = dir.join("program.rs");
    let bin = dir.join("program");
    fs::write(&src, SOURCE).unwrap();
    let row = |name: &str| {
        success(run(
            risp,
            [OsStr::new("effects"), src.as_os_str(), OsStr::new(name)],
        ))
    };
    assert_eq!(row("run-callback").trim(), "((row 0))");
    assert_eq!(row("call-choice").trim(), "(eprint (row 0))");
    assert_eq!(row("write-text").trim(), "(eprint read-file write-file)");
    fs::write(&rust, success(run(risp, [Path::new("metadata"), &src]))).unwrap();
    build(&rust, &dir.join("meta.rlib"), true);
    fs::write(&rust, success(run(risp, [Path::new("emit-script"), &src]))).unwrap();
    build(&rust, &bin, false);
    fs::write(&input, "雪").unwrap();
    for cli in [true, false] {
        let execute = |path: &Path, to: &Path| {
            if cli {
                run(risp, [&src, path, to])
            } else {
                run(&bin, [path, to])
            }
        };
        let ok = execute(&input, &dest);
        assert_eq!(ok.status.code(), Some(7), "{ok:?}");
        assert_eq!(ok.stdout, "callback\n雪\n".as_bytes());
        assert_eq!(ok.stderr, b"read\ninner\n");
        assert_eq!(fs::read_to_string(&dest).unwrap(), "雪!");
        fs::write(&dest, "keep").unwrap();
        let missing = execute(&dir.join("absent"), &dest);
        assert_eq!(missing.status.code(), Some(1));
        assert!(missing.stdout.is_empty() && !missing.stderr.is_empty());
        assert!(!missing.stderr.starts_with(b"read\n"));
        assert_eq!(fs::read(&dest).unwrap(), b"keep");
        let unwritable = execute(&input, &dir);
        assert_eq!(unwritable.status.code(), Some(1));
        assert!(unwritable.stderr.starts_with(b"read\n") && unwritable.stdout.is_empty());
    }
    // The CLI handles a script's successful payload or diagnostic once at the boundary.
    for (ty, value, status) in [("Unit", "(unit)", 0), ("U32", "258", 2)] {
        fs::write(&src, format!("(def main () ((s String)) (Result {ty}) (if (string-equal s \"yes\") (ok {value}) (err {ty} s)))")).unwrap();
        fs::write(&rust, success(run(risp, [Path::new("emit-script"), &src]))).unwrap();
        build(&rust, &bin, false);
        for (arg, code, err) in [("yes", status, ""), ("no", 1, "no\n"), ("", 1, "\n")] {
            for out in [
                run(risp, [src.as_os_str(), OsStr::new(arg)]),
                run(&bin, [arg]),
            ] {
                assert_eq!(out.status.code(), Some(code));
                assert!(out.stdout.is_empty());
                assert_eq!(out.stderr, err.as_bytes());
            }
        }
    }

    // A library using a short constructor is independent of a caller's ordinary function named ok.
    fs::write(
        dir.join("library.risp"),
        "(def answer () () (Result U32) (ok 2))",
    )
    .unwrap();
    fs::write(&src, "(import \"library.risp\" answer) (def ok () ((x U32)) U32 x) (def main () () (Result U32) (begin (let t (answer)) (let-ok n t) (result-ok (ok n))))").unwrap();
    let linked = run(risp, [&src]);
    assert_eq!(linked.status.code(), Some(2), "{linked:?}");
    // Public call transport includes nested results independently of the module signatures.
    fs::write(&src, "(def id ((T)) ((a T)) T a)").unwrap();
    for val in [
        "(ok (ok (word 3)))",
        "(ok (err (string \"diagnostic\")))",
        "(err (string \"\"))",
    ] {
        let args = ["id", "--type", "(Result (Result U32))", val];
        let invoke = |which: &str| {
            let mut c = Command::new(risp);
            success(c.arg(which).arg(&src).args(args).output().unwrap())
        };
        assert_eq!(invoke("run"), format!("{val}\n"));
        fs::write(&rust, invoke("emit")).unwrap();
        build(&rust, &bin, false);
        assert_eq!(success(run(&bin, [] as [&str; 0])), format!("{val}\n"));
    }
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn result_owns_only_the_selected_payload_and_survives_portable_calls() {
    let m = prepare("(def forward ((T)) ((r (Result T))) (Result T) (begin (let-ok x r) (ok x)))")
        .unwrap();
    for encoded in ["(ok (string \"x\"))", "(err (string \"\"))"] {
        let value = host::parse_value(encoded).unwrap();
        let returned = m
            .invoke("forward", &[Type::String], vec![value.clone()])
            .unwrap();
        assert_eq!(returned, value);
        assert_eq!(host::encode(&returned).unwrap(), encoded);
    }
    let msg = Value::String("wrong".into());
    assert!(m.invoke("forward", &[Type::String], vec![msg]).is_err());
    for source in [
        "(def bad () () U32 (begin (let-ok x (ok 1)) x))",
        "(def bad () () (Result Bool) (begin (let-ok x 3) (ok #t)))",
        "(def bad () ((r (Result String))) Unit (begin (let-ok s r) (print s) (ok s)))",
        "(def bad () ((r (Result U32))) U32 (match-result r (ok x x) (err why why)))",
        "(def bad () ((r (Result U32))) U32 (match-result r (ok x x) (err why x)))",
        "(def bad () ((r (Result U32))) String (begin (let-mut s \"a\") (drop s) (drop (begin (let-ok n r) (assign-root s \"new\") (ok n))) s))",
    ] { assert!(prepare(source).is_err(), "accepted {source}"); }
}

#[test]
fn repl_infers_persistent_bindings_without_replaying_effects() {
    let mut child = Command::new(env!("CARGO_BIN_EXE_risp"))
        .arg("repl")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(
            br#"(let r (begin (print "once") (ok 2)))
:type r
(match-result r (ok n (add n 1)) (err e 0))
"#,
        )
        .unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(out.stderr.is_empty(), "{out:?}");
    assert_eq!(success(out), "once\n(Result U32)\n(word 3)\n");
}
