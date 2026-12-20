use risp_compiler::emit_call;
use risp_kernel::{prepare, Datum, Kind, Type, Value};
use std::{
    env, fs,
    io::Write,
    process::{Command, Output, Stdio},
    sync::atomic::{AtomicUsize, Ordering},
};

static NEXT: AtomicUsize = AtomicUsize::new(0);

fn run_native(source: &str, export: &str, types: &[Type], args: &[Value], stdin: &[u8]) -> Output {
    let ready = prepare(source).expect("prepare source");
    let image = emit_call(&ready, export, types, args).expect("emit image and wrapper");
    let dir = env::temp_dir().join(format!(
        "risp-core-native-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    fs::create_dir(&dir).unwrap();
    let file = dir.join("image.rs");
    fs::write(&file, image).unwrap();
    let executable = dir.join(format!("run{}", env::consts::EXE_SUFFIX));
    let build = Command::new(env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()))
        .arg("--edition=2021")
        .arg(&file)
        .arg("-o")
        .arg(&executable)
        .output()
        .unwrap();
    assert!(
        build.status.success(),
        "artifact at {}\n{}",
        file.display(),
        String::from_utf8_lossy(&build.stderr)
    );
    let mut child = Command::new(executable)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .unwrap();
    child.stdin.take().unwrap().write_all(stdin).unwrap();
    let out = child.wait_with_output().unwrap();
    fs::remove_dir_all(dir).unwrap();
    out
}

fn native(source: &str, export: &str, types: &[Type], args: &[Value], expected: &str) {
    let out = run_native(source, export, types, args, &[]);
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(String::from_utf8(out.stdout).unwrap().trim(), expected);
}

#[test]
fn deferred_answers_and_higher_order_effects() {
    native(
        include_str!("../../examples/resume.risp"),
        "counted",
        &[],
        &[],
        "body\nsecond\nfirst\n(word 42)",
    );
    native(
        include_str!("../../examples/handler-callbacks.risp"),
        "main",
        &[],
        &[],
        "info: ready",
    );
    let src = r#"(effect Env (ask () U32))
      (def run () () U32
        (handle (if (is-zero (perform Env.ask)) 10 0)
          (Env.ask (k) (add (resume k 0) 2))))"#;
    native(src, "run", &[], &[], "(word 12)");
}

#[test]
fn operands_and_nested_handler_groups_have_distinct_scopes() {
    let program = r#"
      (effect E (ask () String) (notify (String) Unit))
      ;; User-defined err takes ordinary operands, unlike the result constructor.
      (def err () ((left String) (right String)) String (string-concat left right))
      (def before () () String (begin (print "before") "<"))
      (def after () () String (begin (print "after") ">"))
      (def run () () Unit
        (print
          (handle
            (handle
              (handle (begin (let s (perform E.ask)) (perform E.notify "inside") s)
                (E.notify (s k) (begin (eprint s) (resume k (unit)))))
              (E.ask (k)
                (begin
                  (let result (err (before) (string-concat (resume k "body") (after))))
                  (perform E.notify "outside")
                  result)))
            (E.notify (s k) (begin (print s) (resume k (unit)))))))"#;
    let out = run_native(program, "run", &[], &[], b"");
    assert!(out.status.success());
    assert_eq!(out.stdout, b"before\nafter\noutside\n<body>\n");
    assert_eq!(out.stderr, b"inside\n");
}

#[test]
fn outstanding_actions_use_an_iterative_stack() {
    let program = r#"(effect Tick (take () Unit))
        (def count () ((line String)) U32
          (handle
            (begin (for-each cell (string-split line ",") (perform Tick.take)) 0)
            (Tick.take (k) (add (resume k (unit)) 1))))
        (def main () () Unit (print (format-u32 (count (read-line)))))"#;
    let line = ",".repeat(49_999);
    let module = prepare(program).unwrap();
    let count = module
        .invoke("count", &[], vec![Value::String(line.clone())])
        .unwrap();
    assert_eq!(count, Value::U32(50_000));
    let out = run_native(program, "main", &[], &[], format!("{line}\n").as_bytes());
    assert!(out.status.success());
    assert_eq!(out.stdout, b"50000\n");
}

#[test]
fn operation_replies_feed_the_surrounding_native_expression() {
    let program = r#"(effect Env (number () U32))
        (effect Unused (format (Date) Json))
        (def read () () U32 (perform Env.number))
        (def run () () U32
          (add (handle (read) (Env.number (k) (resume k 40)))
               (handle (read) (Env.number (k) (resume k 2)))))"#;
    let module = prepare(program).unwrap();
    assert_eq!(module.invoke("run", &[], vec![]).unwrap(), Value::U32(42));
    native(program, "run", &[], &[], "(word 42)");
}

#[test]
fn a_clause_cannot_see_handlers_nested_inside_its_scope() {
    let program = r#"(effect Log (log (String) Unit))
        (effect Ask (query () String))
        (def run () () Unit
          (handle
            (handle
              (handle (perform Log.log (perform Ask.query))
                (Log.log (text k) (begin (eprint text) (resume k (unit)))))
              (Ask.query (k) (begin (perform Log.log "request") (resume k "reply"))))
            (Log.log (text k) (begin (print text) (resume k (unit))))))"#;
    let out = run_native(program, "run", &[], &[], &[]);
    assert!(out.status.success());
    assert_eq!(out.stdout, b"request\n");
    assert_eq!(out.stderr, b"reply\n");
}

#[test]
fn unhandled_operations_are_rejected_before_generating_an_entry() {
    let module = prepare(
        r#"(effect Env (number () U32))
           (def main () () U32 (begin (print "never") (perform Env.number)))"#,
    )
    .unwrap();
    for result in [
        emit_call(&module, "main", &[], &[]),
        risp_compiler::emit_script(&module),
        risp_compiler::emit_restricted_script(&module, &[]),
    ] {
        let error = result.unwrap_err();
        assert_eq!(error.kind, Kind::StaticError);
        assert!(error.message.contains("Env"), "{error}");
    }
}

#[test]
fn library_and_portable_data() {
    let lib = include_str!("../../stdlib/core.risp");
    let inspect = "(def inspect () ((tree Datum)) (Pair Bool (Pair U32 Datum))
         (begin (let tag Bool (is-cons (share tree)))
                (let count U32 (spine (share tree)))
                (pair tag (pair count tree))))";
    let input = Datum::Cons(Box::new(Datum::Bool(false)), Box::new(Datum::Num(9)));
    native(
        &format!("{}\n{}", lib, inspect),
        "inspect",
        &[],
        &[Value::Datum(input)],
        "(pair (boolean #t) (pair (word 1) (datum (cons (bool #f) (num 9)))))",
    );
    native(
        lib,
        "singleton-symbol",
        &[],
        &[Value::Symbol("from-host".into())],
        "(datum (cons (sym from-host) nil))",
    );
}

#[test]
fn functions_generics_and_wrapping_arithmetic() {
    native(
        "(def twice ((A Copy)) ((x A)) (Pair A A) (pair x x))",
        "twice",
        &[Type::Symbol],
        &[Value::Symbol("match".into())],
        "(pair (symbol match) (symbol match))",
    );
    native(
        "(def main () ((x U32)) U32
             (invoke (lambda ((n U32)) U32 (add n 1)) x))",
        "main",
        &[],
        &[Value::U32(u32::MAX)],
        "(word 0)",
    );
    native(
        "(def id ((A)) ((x A)) A x)
            (def app () () Datum (invoke (fn-val id Datum) (quote (7 x))))",
        "app",
        &[],
        &[],
        "(datum (cons (num 7) (cons (sym x) nil)))",
    );
}

#[test]
fn assignments_and_projected_loans() {
    native(
        include_str!("../../ownership/last-use.risp"),
        "last-use",
        &[],
        &[],
        "(word 3)",
    );
    let source = "(view second (a) ((r (ref-mut a (Pair Datum U32)))) (ref-mut a U32)
                     (let pad U32 7 (project r 1)))
                  (def adjust () ((mut p (Pair Datum U32))) U32
                     (begin (borrow r (via second) p)
                            (write-ref r (add (load r) 1))
                            (replace-place (field p 1) (add (field p 1) 2))
                            (field p 1)))";
    native(
        source,
        "adjust",
        &[],
        &[Value::Pair(
            Box::new(Value::Datum(Datum::Nil)),
            Box::new(Value::U32(40)),
        )],
        "(word 43)",
    );
}

#[test]
fn wrappers_validate_inputs_before_emitting() {
    let ready = prepare(include_str!("../../stdlib/core.risp")).unwrap();
    assert_eq!(
        emit_call(
            &ready,
            "spine",
            &[],
            &[Value::Datum(Datum::Sym("invalid!".into()))]
        )
        .unwrap_err()
        .kind,
        Kind::InterfaceError
    );
    assert_eq!(
        emit_call(&ready, "missing", &[], &[]).unwrap_err().kind,
        Kind::InterfaceError
    );
}

#[test]
fn native_host_values_escape_and_preserve_utf8() {
    let text = "line\n\t\0\"\\🌍";
    native(
        "(def echo () ((s String)) String s)",
        "echo",
        &[],
        &[Value::String(text.into())],
        &format!("(string {})", risp_kernel::string_literal(text)),
    );
}

#[test]
fn native_host_calls_share_streams_files_and_indirect_context() {
    let src = r#"
      (def say () ((s String)) Unit (print s))
      (def main () ((to String) (from String)) Unit
        (begin (write-file to (read-line))
               (eprint "status")
               (invoke (fn-val say) (read-file from))))
      (def quiet () () Unit (unit))"#;
    let file = env::temp_dir().join(format!(
        "risp-io-example-{}-{}",
        std::process::id(),
        NEXT.fetch_add(1, Ordering::Relaxed)
    ));
    let path = Value::String(file.to_str().unwrap().into());
    let out = run_native(
        src,
        "main",
        &[],
        &[path.clone(), path],
        "héllo 🌍\r\n".as_bytes(),
    );
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(out.stdout, "héllo 🌍\n".as_bytes());
    assert_eq!(out.stderr, b"status\n");
    assert_eq!(fs::read_to_string(&file).unwrap(), "héllo 🌍");
    fs::remove_file(&file).unwrap();
    native(src, "quiet", &[], &[], "unit");
}

#[test]
fn native_unavailable_input_is_a_host_error() {
    for (body, op) in [
        ("(read-line)", "read-line"),
        ("(signal-pending)", "signal-pending"),
    ] {
        let ty = if op == "read-line" { "String" } else { "Bool" };
        let src = format!("(def main () () {ty} {body})");
        let out = run_native(&src, "main", &[], &[], &[]);
        assert!(!out.status.success());
        assert!(out.stdout.is_empty());
        let error = String::from_utf8(out.stderr).unwrap();
        assert!(error.contains("HostError") && error.contains(op), "{error}");
    }
}

#[test]
fn native_next_line_reports_eof_and_preserves_empty_lines() {
    let src =
        "(def lines () () (Pair (Pair Bool String) (Pair (Pair Bool String) (Pair Bool String)))
        (pair (next-line) (pair (next-line) (next-line))))";
    let out = run_native(src, "lines", &[], &[], b"\r\nlast");
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
    assert_eq!(out.stdout, b"(pair (pair (boolean #t) (string \"\")) (pair (pair (boolean #t) (string \"last\")) (pair (boolean #f) (string \"\"))))\n");
}

#[test]
fn script_word_counts_and_map_keys_agree_across_engines() {
    let source = r#"
      (def count () ((text String)) (Map U32)
        (begin (let-mut counts (Map U32) (map-empty U32))
               (for-each word (string-split (string-trim text) ",")
                 (begin (let n U32 (map-get-or counts word 0))
                        (assign-root counts (map-put counts word (add n 1)))
                        (unit)))
               counts))
      (def summary () ((text String)) (Pair (List String) (Map U32))
        (begin (let counts (Map U32) (count text))
               (pair (map-keys counts) counts)))"#;
    let arg = Value::String("  雪,one,雪  ".into());
    let expected = Value::Pair(
        Box::new(Value::List(vec![
            Value::String("one".into()),
            Value::String("雪".into()),
        ])),
        Box::new(Value::Map(
            [("one".into(), Value::U32(1)), ("雪".into(), Value::U32(2))].into(),
        )),
    );
    assert_eq!(
        prepare(source)
            .unwrap()
            .invoke("summary", &[], vec![arg.clone()])
            .unwrap(),
        expected
    );
    native(
        source,
        "summary",
        &[],
        &[arg],
        r#"(pair (list (string "one") (string "雪")) (map ((string "one") (word 1)) ((string "雪") (word 2))))"#,
    );
}

#[test]
fn script_lookup_snapshots_before_effectful_fallback() {
    let source = r#"
      (def read () () (Pair String String)
        (begin (let-mut words (List String) (list String "old"))
               (let old String (list-get-or words 0
                 (begin (assign-root words (list String "new")) "fallback")))
               (pair old (list-get-or words 0 "missing"))))"#;
    let expected = Value::Pair(
        Box::new(Value::String("old".into())),
        Box::new(Value::String("new".into())),
    );
    assert_eq!(
        prepare(source)
            .unwrap()
            .invoke("read", &[], vec![])
            .unwrap(),
        expected
    );
    native(
        source,
        "read",
        &[],
        &[],
        r#"(pair (string "old") (string "new"))"#,
    );
}

#[test]
fn script_collection_callbacks_preserve_rows_and_visit_order() {
    let source = include_str!("../../examples/foreach-callbacks.risp");
    let ready = prepare(source).unwrap();
    assert_eq!(
        ready.effect_scheme("visit").unwrap().to_string(),
        "((row 0))"
    );
    assert_eq!(ready.effect_scheme("run").unwrap().to_string(), "(print)");
    let emitted = risp_compiler::emit_module(&ready).unwrap();
    let visitor = include_str!("../../conformance/foreach-visitor.rs");
    assert_eq!(
        emitted
            .lines()
            .filter(|line| line.starts_with("fn g2("))
            .count(),
        1
    );
    assert!(emitted.contains(visitor));
    native(source, "run", &[], &[], "A雪\nB雪");
}

#[test]
fn string_tail_removes_one_unicode_scalar_and_keeps_the_source() {
    let source = r#"(def run () () (List String)
        (begin (let text "🌍雪")
          (list String (string-tail "") (string-tail "雪")
            (string-tail text) (string-tail "é") text)))"#;
    let program = prepare(source).unwrap();
    assert_eq!(program.effect_scheme("run").unwrap().to_string(), "()");
    let values = ["", "", "雪", "\u{301}", "🌍雪"];
    assert_eq!(
        program.invoke("run", &[], vec![]).unwrap(),
        Value::List(values.map(|s| Value::String(s.into())).to_vec())
    );
    native(
        source,
        "run",
        &[],
        &[],
        r#"(list (string "") (string "") (string "雪") (string "́") (string "🌍雪"))"#,
    );
    for expr in [
        "(string-tail)",
        "(string-tail 1)",
        "(string-tail \"\" \"\")",
    ] {
        assert!(prepare(&format!("(def bad () () String {expr})")).is_err());
    }
}

#[test]
fn script_text_parsing_and_generic_collections() {
    let source = r#"
      (def lookup ((A)) ((xs (List A)) (index U32) (fallback A)) A
        (list-get-or xs index fallback))
      (def run () () (List String)
        (begin (let n (Pair Bool U32) (parse-u32 "4294967295"))
               (let too-big (Pair Bool U32) (parse-u32 "4294967296"))
               (let dir String (path-parent "dir/item"))
               (let path String (path-join dir (path-name "foo/file")))
               (let words (List String) (list String path))
               (let joined String (string-join words "|"))
               (let found Bool (string-contains joined "file"))
               (let same Bool (string-equal joined "dir/file"))
               (let result (List String) (if found
                   (list-push words (format-u32 (field n 1))) (list String)))
               (list-push result ((inst lookup String) (list String) 7
                 (if (field too-big 0) "bad" (if same "ok" "bad"))))))"#;
    let expected: Vec<_> = ["dir/file", "4294967295", "ok"]
        .into_iter()
        .map(|s| Value::String(s.into()))
        .collect();
    assert_eq!(
        prepare(source).unwrap().invoke("run", &[], vec![]).unwrap(),
        Value::List(expected)
    );
    native(
        source,
        "run",
        &[],
        &[],
        r#"(list (string "dir/file") (string "4294967295") (string "ok"))"#,
    );
}

#[test]
fn script_loop_checks_ownership_at_the_back_edge_and_zero_iterations() {
    for source in [
        r#"(def bad () ((text String)) Unit (for-each item (list U32 1 2) (print text)))"#,
        r#"(def bad () ((mut text String)) String
          (begin (drop text) (for-each i (list U32) (begin (assign-root text "set") (unit))) text))"#,
        r#"(def bad () ((mut text String)) Unit
          (begin (borrow r shared text)
                 (for-each i (list U32 1 2) (begin (touch r) (assign-root text "set") (unit)))
                 (unit)))"#,
        r#"(def bad () () Unit (for-each i (list U32 1) i))"#,
        r#"(def bad () () Bool (string-equal #t #f))"#,
        r#"(def bad () () (Map U32) (map-put (map-empty U32) "k" #f))"#,
    ] {
        assert_eq!(
            prepare(source).unwrap_err().kind,
            Kind::StaticError,
            "{source}"
        );
        let image = risp_compiler::comparison_image(source).unwrap();
        let dir = env::temp_dir().join(format!(
            "risp-script-metadata-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&dir).unwrap();
        let path = dir.join("image.rs");
        fs::write(&path, image).unwrap();
        let out = Command::new(env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()))
            .args(["--edition=2021", "--crate-type=lib", "--emit=metadata"])
            .arg(&path)
            .arg("--out-dir")
            .arg(&dir)
            .output()
            .unwrap();
        assert!(!out.status.success(), "rustc accepted {source}");
        fs::remove_dir_all(dir).unwrap();
    }
}

#[test]
fn numeric_dates_interpreted_and_native() {
    let source = r#"
      (def values () () (List String)
        (begin
          (let leap (Pair Bool Date) (date-parse "2000-02-29"))
          (let d Date (field leap 1))
          (let prior (Pair Bool Date) (date-add-days d -1))
          (let q (Pair Bool I64) (i64-div -13 4i64))
          (let r (Pair Bool I64) (i64-rem -13 +4))
          (let f (Pair Bool F64) (parse-f64 "-2.5E+1"))
          (let n (Pair Bool I64) (f64-to-i64 -3.9))
          (let huge (Pair Bool I64) (i64-checked-mul +9223372036854775807 +2))
          (list String
            (date-format (field prior 1))
            (format-i64 (date-days-between d (field prior 1)))
            (format-i64 (date-weekday d))
            (format-i64 (i64-add +9223372036854775807 +1))
            (format-i64 (field q 1)) (format-i64 (field r 1))
            (format-f64 (f64-add (field f 1) (f64-mul -1.25e+2 2f64)))
            (format-i64 (field n 1))
            (if (field huge 0) "bad" "overflow")
            (if (f64-is-nan (f64-div 0.0 -0.0)) "nan" "bad"))))"#;
    let expected = [
        "2000-02-28",
        "-1",
        "2",
        "-9223372036854775808",
        "-3",
        "-1",
        "-275",
        "-3",
        "overflow",
        "nan",
    ];
    let ready = prepare(source).unwrap();
    assert_eq!(ready.effect_scheme("values").unwrap().to_string(), "()");
    assert_eq!(
        ready.invoke("values", &[], vec![]).unwrap(),
        Value::List(
            expected
                .iter()
                .map(|s| Value::String(s.to_string()))
                .collect()
        )
    );
    let value = expected
        .iter()
        .map(|s| format!("(string \"{s}\")"))
        .collect::<Vec<_>>()
        .join(" ");
    native(source, "values", &[], &[], &format!("(list {value})"));
}

#[test]
fn portable_numeric_dates_cross_generic_native_wrapper() {
    use risp_kernel::numbers::{Date, Float};
    let source = "(def same ((T Copy)) ((x T)) T x)";
    let ty = Type::Pair(
        Box::new(Type::Date),
        Box::new(Type::Pair(Box::new(Type::I64), Box::new(Type::F64))),
    );
    let value = Value::Pair(
        Box::new(Value::Date(Date::parse("9999-12-31").unwrap())),
        Box::new(Value::Pair(
            Box::new(Value::I64(i64::MIN)),
            Box::new(Value::F64(Float::new(-0.0))),
        )),
    );
    native(
        source,
        "same",
        &[ty],
        &[value],
        r#"(pair (date "9999-12-31") (pair (i64 -9223372036854775808) (f64 "-0")))"#,
    );
}

#[test]
fn numeric_date_metadata_accepts_and_rejects_mixed_types() {
    for (body, accepted) in [
        ("(i64-equal (date-days-between x x) (u32-to-i64 0))", true),
        ("(f64-equal -1.5E+2 (i64-to-f64 -150))", true),
        ("(f64-equal +3 3.0)", false),
        ("(i64-equal +3 3)", false),
        ("(date-lt x +1)", false),
    ] {
        let source = format!("(def test () ((x Date)) Bool {body})");
        assert_eq!(prepare(&source).is_ok(), accepted);
        let image = risp_compiler::comparison_image(&source).unwrap();
        let dir = env::temp_dir().join(format!(
            "risp-numeric-meta-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir(&dir).unwrap();
        let path = dir.join("meta.rs");
        fs::write(&path, image).unwrap();
        let out = Command::new(env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()))
            .args(["--edition=2021", "--crate-type=lib", "--emit=metadata"])
            .arg(path)
            .arg("--out-dir")
            .arg(&dir)
            .output()
            .unwrap();
        assert_eq!(
            out.status.success(),
            accepted,
            "{source}\n{}",
            String::from_utf8_lossy(&out.stderr)
        );
        fs::remove_dir_all(dir).unwrap();
    }
}
