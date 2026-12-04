use risp_compiler::emit_module;
use risp_kernel::{prepare, HostIo, Kind};
use std::{env, fs, process::Command};

// The emitted module contains its own HostIo trait. Compile the same explicit
// host implementation against that trait and against the kernel's trait.
include!("support/scripted_host.rs");

#[test]
fn interpreter_and_native_preserve_partial_effects_and_stop_on_error() {
    let source = r#"(def run () () Unit
      (begin (let failed (Pair Bool (Pair Unit String)) (try-write-file "damaged" "abcdef"))
             (drop (if (field failed 0) (print "unexpected success") (print (field (field failed 1) 1))))
             (print (read-file "damaged"))
             (let first (Pair Bool String) (next-line))
             (print (field first 1))
             (eprint (if (signal-pending) "signaled" "clear"))
             (write-file "saved" (read-line))
             (drop (apply (acquire (fn-val writer) "damaged")
                          (read-file (read-line))))
             (print "unreachable")))
      (def apply () ((write (Fn (String) Unit)) (text String)) Unit (invoke write text))
      (def acquire () ((factory (Fn (String) (Fn (String) Unit))) (path String)) (Fn (String) Unit)
        (invoke factory path))
      (def writer () ((path String)) (Fn (String) Unit)
        (begin (eprint "opening") (lambda ((text String)) Unit (write-file path text))))"#;
    let module = prepare(source).unwrap();
    let offset = source.find("(write-file path").unwrap();
    let mut host = ScriptedHost::new();
    let error = module
        .invoke_with_host("run", &[], vec![], None, &mut host)
        .unwrap_err();
    assert_eq!(error.kind, Kind::HostError);
    assert_eq!(error.offset, offset);
    assert_eq!(error.message, "write-file: partial write");
    let expected_events = [
        ("write-file \"damaged\" \"abcdef\"", "partial write"),
        ("print \"partial write\"", "ok"),
        ("read-file \"damaged\"", "ab"),
        ("print \"ab\"", "ok"),
        ("next-line", "Some(\"hello\")"),
        ("print \"hello\"", "ok"),
        ("signal-pending", "true"),
        ("eprint \"signaled\"", "ok"),
        ("read-line", "saved text"),
        ("write-file \"saved\" \"saved text\"", "ok"),
        ("eprint \"opening\"", "ok"),
        ("read-line", "source"),
        ("read-file \"source\"", "A🌍B"),
        ("write-file \"damaged\" \"A🌍B\"", "partial write"),
    ];
    assert_eq!(
        host.events,
        expected_events.map(|(q, r)| (q.into(), r.into()))
    );
    assert_eq!(host.stdout, b"partial write\nab\nhello\n");
    assert_eq!(host.stderr, b"signaled\nopening\n");
    assert_eq!(host.files["saved"], b"saved text");
    assert_eq!(host.files["damaged"], [b'A', 0xf0]);
    assert!(!host.pending);
    assert_eq!(host.input, ["remaining"]);

    let invoke = format!(
        r#"
        let mut h = ScriptedHost::new();
        let error = super::g0(&mut h).unwrap_err();
        assert_eq!(error.kind(), std::io::ErrorKind::Other);
        assert_eq!(error.to_string(), "HostError at byte {offset}: write-file: partial write");
    "#
    );
    compare_native_host("partial-write", &module, &invoke, &host);
}

#[test]
fn recoverable_copy_keeps_binary_prefix_and_continues_in_both_engines() {
    let source = r#"(def run () () Unit
      (begin (let copied (Pair Bool (Pair Unit String)) (try-copy-file "image" "backup"))
             (drop (if (field copied 0) (print "unexpected") (eprint (field (field copied 1) 1))))
             (write-file "next" "continued")))"#;
    let module = prepare(source).unwrap();
    let mut host = ScriptedHost::with_copy_fixture();
    assert_eq!(
        module
            .invoke_with_host("run", &[], vec![], None, &mut host)
            .unwrap(),
        risp_kernel::Value::Unit
    );
    assert_eq!(
        host.events,
        [
            (r#"copy-file "image" "backup""#.into(), "disk full".into()),
            (r#"eprint "disk full""#.into(), "ok".into()),
            (r#"write-file "next" "continued""#.into(), "ok".into()),
        ]
    );
    assert!(host.stdout.is_empty());
    assert_eq!(host.stderr, b"disk full\n");
    assert_eq!(host.files["image"], [0xff, 0x00, 0x80, 0x41]);
    assert_eq!(host.files["backup"], [0xff, 0x00]);
    assert_eq!(host.files["next"], b"continued");
    compare_native_host(
        "partial-copy",
        &module,
        "let mut h = ScriptedHost::with_copy_fixture(); super::g0(&mut h).unwrap();",
        &host,
    );
}

fn compare_native_host(
    label: &str,
    module: &risp_kernel::Ready,
    invoke: &str,
    host: &ScriptedHost,
) {
    let dir = env::temp_dir().join(format!("risp-{label}-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let mut rust = emit_module(module).unwrap();
    rust.push_str("\nmod scripted {\nuse super::HostIo;\n");
    rust.push_str(include_str!("support/scripted_host.rs"));
    rust.push_str(&format!(
        r#"
        pub fn run() {{
            {invoke}
            println!("{{h:?}}");
        }}
    }}
    fn main() {{ scripted::run() }}
    "#
    ));
    let src = dir.join("partial.rs");
    fs::write(&src, rust).unwrap();
    let bin = dir.join(format!("run{}", env::consts::EXE_SUFFIX));
    let build = Command::new(env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()))
        .arg("--edition=2021")
        .arg(src)
        .arg("-o")
        .arg(&bin)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "{}",
        String::from_utf8_lossy(&build.stderr)
    );
    let native = Command::new(bin).output().unwrap();
    fs::remove_dir_all(dir).unwrap();
    assert!(
        native.status.success(),
        "{}",
        String::from_utf8_lossy(&native.stderr)
    );
    assert_eq!(native.stdout, format!("{host:?}\n").as_bytes());
}
