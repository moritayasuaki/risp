use risp_interpreter::{analyze, host, prepare, Kind, Value};
use std::io::Write;
use std::process::{Command, Output, Stdio};

fn cli(args: &[&str], input: &[u8]) -> Output {
    let mut child = Command::new(env!("CARGO_BIN_EXE_risp"))
        .args(args)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(input).unwrap();
    child.wait_with_output().unwrap()
}

#[test]
fn greeting_and_pure_unit_have_distinct_cli_output() {
    let program = include_bytes!("../../examples/hello-world.risp");
    let hello = cli(&["run", "-", "hello"], program);
    assert!(hello.status.success());
    assert_eq!(hello.stdout, b"Hello, world!\n");
    assert!(hello.stderr.is_empty());
    let silent = cli(&["run", "-", "hello"], b"(def hello () () Unit (unit))");
    assert!(silent.status.success());
    assert_eq!(silent.stdout, b"unit\n");
    let traced = cli(&["trace", "-", "hello"], program);
    assert!(traced.status.success());
    assert_eq!(traced.stdout, hello.stdout);
    assert!(String::from_utf8(traced.stderr)
        .unwrap()
        .contains("(return unit)"));
}

#[test]
fn generated_text_runs_only_at_the_final_stage() {
    let program = r#"(staged 1 (base)
      (emit say (String) Unit (code ((message String)) Unit (print message))))"#;
    let check = cli(&["check", "-"], program.as_bytes());
    assert!(
        check.status.success(),
        "{}",
        String::from_utf8_lossy(&check.stderr)
    );
    assert_eq!(check.stdout, b"Ready (say)\n");
    let out = cli(
        &["run", "-", "say", r#"(string "雪; () \")")"#],
        program.as_bytes(),
    );
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(out.stdout, "雪; () \")\n".as_bytes());
    let residual = prepare(program).unwrap();
    assert_eq!(
        prepare(residual.residual()).unwrap().residual(),
        residual.residual()
    );
    assert!(residual.try_typing_certificate().is_err());
}

#[test]
fn lf_rejects_transitive_io_before_replay_even_in_an_untaken_branch() {
    let source = r#"
      (def helper () ((x U32)) U32 (begin (print "side effect") x))
      (def tested () ((x U32)) U32 (if #f (helper x) x))
      (lf (theorem claim (Returns (core tested) 41 41) (by-run tested 41 32)))"#;
    analyze(source).unwrap();
    let result = cli(&["check", "-"], source.as_bytes());
    assert!(!result.status.success());
    assert!(result.stdout.is_empty());
    assert!(String::from_utf8(result.stderr)
        .unwrap()
        .contains("free of host effects"));
    assert_eq!(prepare(source).unwrap_err().kind, Kind::StaticError);
}

#[test]
fn string_host_values_keep_their_type_and_escape_round_trip() {
    let x = Value::String("snow 雪, quote \"; newline\n and NUL\0".into());
    let spelling = host::encode(&x).unwrap();
    assert_eq!(host::parse_value(&spelling).unwrap(), x);
    let ready = prepare("(def id () ((x String)) String x)").unwrap();
    assert_eq!(ready.invoke("id", &[], vec![x.clone()]).unwrap(), x);
    assert_eq!(
        ready
            .invoke("id", &[], vec![Value::Symbol("x".into())])
            .unwrap_err()
            .kind,
        Kind::InterfaceError
    );
    assert!(host::parse_value(r#"(string hello)"#).is_err());
}

#[test]
fn echo_handles_blank_lines_crlf_and_normal_eof() {
    let source = concat!(env!("CARGO_MANIFEST_DIR"), "/../examples/text-io.risp");
    let echoed = cli(&["run", source, "echo"], "雪\r\n\r\nlast".as_bytes());
    assert!(
        echoed.status.success(),
        "{}",
        String::from_utf8_lossy(&echoed.stderr)
    );
    assert_eq!(echoed.stdout, "雪\n\nlast\n".as_bytes());
    assert!(echoed.stderr.is_empty());
}

#[test]
fn script_collection_host_encoding_and_staged_runtime_types() {
    let spelling = r#"(map ((string "a") (list (string "雪") (string ""))) ((string "b") (list)))"#;
    let args = host::parse_value(spelling).unwrap();
    assert_eq!(host::encode(&args).unwrap(), spelling);
    assert!(host::parse_value(r#"(map ((string "x") (word 0)) ((string "x") (word 1)))"#).is_err());
    let src = r#"(staged 1 (base)
        (emit test ((Map (List String))) (List String)
            (code ((values (Map (List String)))) (List String)
                (map-get-or values "a" (list String)))))"#;
    let program = prepare(src).unwrap();
    assert_eq!(
        program.invoke("test", &[], vec![args]).unwrap(),
        Value::List(vec![
            Value::String("雪".into()),
            Value::String(String::new())
        ])
    );
    assert_eq!(
        program
            .invoke(
                "test",
                &[],
                vec![Value::Map([("x".into(), Value::Bool(true))].into())]
            )
            .unwrap_err()
            .kind,
        Kind::InterfaceError
    );
}
