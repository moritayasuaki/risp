use risp_compiler::emit_module;
use risp_kernel::{prepare, ControlEvent, HostIo, Kind};
use std::{env, fs, process::Command};

// The emitted module contains its own HostIo trait. Compile the same explicit
// host implementation against that trait and against the kernel's trait.
include!("support/scripted_host.rs");

#[test]
fn body_and_post_failures_skip_only_the_outstanding_actions() {
    let module = prepare(
        r#"(effect Visit (enter (String) Unit))
           (def run () ((body String) (post String)) U32
             (handle
               (begin (perform Visit.enter "first")
                      (perform Visit.enter post)
                      (write-file body "body")
                      40)
               (Visit.enter (path k)
                 (begin (let n (resume k (unit)))
                        (write-file path (format-u32 n))
                        (add n 1)))))"#,
    )
    .unwrap();
    for (body, post, completed) in [
        ("body", "second", 2),
        ("body", "damaged", 1),
        ("damaged", "second", 0),
    ] {
        let mut host = ScriptedHost::new();
        let result = module.invoke_with_host(
            "run",
            &[],
            vec![
                risp_kernel::Value::String(body.into()),
                risp_kernel::Value::String(post.into()),
            ],
            None,
            &mut host,
        );
        let mut events = vec![
            "Create(0)".into(),
            "Resume(0)".into(),
            "Create(1)".into(),
            "Resume(1)".into(),
            format!(r#"write-file "{body}" "body""#),
        ];
        if completed >= 1 {
            events.push(format!(r#"write-file "{post}" "40""#));
        }
        let assertion = if completed == 2 {
            events.push(r#"write-file "first" "41""#.into());
            assert_eq!(result.unwrap(), risp_kernel::Value::U32(42));
            assert_eq!(host.files["first"], b"41");
            "assert_eq!(result.unwrap(), 42);"
        } else {
            assert_eq!(result.unwrap_err().kind, Kind::HostError);
            assert!(!host.files.contains_key("first"));
            assert_eq!(
                host.files["damaged"],
                if completed == 1 { b"40" } else { b"bo" }
            );
            "assert!(result.is_err());"
        };
        assert_eq!(
            host.events.iter().map(|(op, _)| op).collect::<Vec<_>>(),
            events.iter().collect::<Vec<_>>()
        );
        let invoke = format!(
            r#"let mut h = ScriptedHost::new();
               let result = super::g0("{body}".into(), "{post}".into(), &mut super::ControlRun::new(&mut h));
               {assertion}"#
        );
        compare_native_host("deep-handler", &module, &invoke, &host);
    }
}

#[test]
fn a_callback_round_trip_preserves_input_captures_and_file_effects() {
    let module = prepare(
        r#"(effect Decorate (wrap ((Fn (String) Unit)) (Fn (String) Unit)))
           (def run () ((path String)) Unit
             (handle
               (invoke (perform Decorate.wrap (lambda ((s String)) Unit (write-file path s))) (read-line))
               (Decorate.wrap (emit k)
                 (begin
                   (resume k (lambda ((s String)) Unit (invoke emit (string-concat "got " s))))
                   (eprint "saved")))))"#,
    )
    .unwrap();
    let mut host = ScriptedHost::new();
    module
        .invoke_with_host(
            "run",
            &[],
            vec![risp_kernel::Value::String("log".into())],
            None,
            &mut host,
        )
        .unwrap();
    assert_eq!(host.files["log"], b"got hello");
    assert_eq!(
        host.events
            .iter()
            .map(|(op, _)| op.as_str())
            .collect::<Vec<_>>(),
        [
            "Create(0)",
            "Resume(0)",
            "read-line",
            r#"write-file "log" "got hello""#,
            r#"eprint "saved""#,
        ]
    );
    compare_native_host(
        "callback-round-trip",
        &module,
        r#"let mut h = ScriptedHost::new();
           super::g0("log".into(), &mut super::ControlRun::new(&mut h)).unwrap();"#,
        &host,
    );
}

#[test]
fn handler_calls_share_captures_and_resume_in_order_until_a_host_failure() {
    let module = prepare(
        r#"(effect Store
             (ask () String)
             (put (String String) Unit))
           (def run () ((prefix String) (path String)) U32
             (handle
               (begin
                 (perform Store.put "first" (perform Store.ask))
                 (invoke (fn-val work) path))
               (Store.ask (k) (deliver (read-line) k))
               (Store.put (dest text k)
                 (begin (write-file dest (string-concat prefix text)) (resume k (unit))))))
           (def deliver () ((text String) (k (Cont String String))) String (resume k text))
           (def work () ((path String)) U32
             (begin (perform Store.put path (perform Store.ask)) 42))"#,
    )
    .unwrap();
    for path in ["second", "damaged"] {
        let mut host = ScriptedHost::new();
        let result = module.invoke_with_host(
            "run",
            &[],
            vec![
                risp_kernel::Value::String("> ".into()),
                risp_kernel::Value::String(path.into()),
            ],
            None,
            &mut host,
        );
        let mut events = vec![
            "Create(0)".into(),
            "read-line".into(),
            "Resume(0)".into(),
            "Create(1)".into(),
            r#"write-file "first" "> hello""#.into(),
            "Resume(1)".into(),
            "Create(2)".into(),
            "read-line".into(),
            "Resume(2)".into(),
            "Create(3)".into(),
            format!(r#"write-file "{path}" "> saved text""#),
        ];
        assert_eq!(host.files["first"], b"> hello");
        let check = if path == "second" {
            events.push("Resume(3)".into());
            assert_eq!(result.unwrap(), risp_kernel::Value::U32(42));
            assert_eq!(host.files[path], b"> saved text");
            "assert_eq!(result.unwrap(), 42);"
        } else {
            assert_eq!(result.unwrap_err().kind, Kind::HostError);
            assert_eq!(host.files[path], b"> ");
            "assert!(result.is_err());"
        };
        assert_eq!(
            host.events.iter().map(|(op, _)| op).collect::<Vec<_>>(),
            events.iter().collect::<Vec<_>>()
        );
        let invoke = format!(
            r#"let mut h = ScriptedHost::new();
               let result = super::g0("> ".into(), "{path}".into(), &mut super::ControlRun::new(&mut h));
               {check}"#
        );
        compare_native_host("handler-host", &module, &invoke, &host);
    }
}

#[test]
fn nested_handlers_delegate_to_the_outer_scope_and_reinstall_after_resume() {
    let module = prepare(
        r#"(effect Log (log (String) Unit))
           (def run () () Unit
             (handle
               (begin
                 (handle
                   (begin (drop (say "one")) (say "two"))
                   (Log.log (text k)
                     (begin (drop (say (string-concat "> " text))) (resume k (unit)))))
                 (say "done"))
               (Log.log (text k) (begin (print text) (resume k (unit))))))
           (def say () ((text String)) Unit (perform Log.log text))"#,
    )
    .unwrap();
    let mut host = ScriptedHost::new();
    module
        .invoke_with_host("run", &[], vec![], None, &mut host)
        .unwrap();
    assert_eq!(
        host.events
            .iter()
            .map(|(op, _)| op.as_str())
            .collect::<Vec<_>>(),
        [
            "Create(0)",
            "Create(1)",
            r#"print "> one""#,
            "Resume(1)",
            "Resume(0)",
            "Create(2)",
            "Create(3)",
            r#"print "> two""#,
            "Resume(3)",
            "Resume(2)",
            "Create(4)",
            r#"print "done""#,
            "Resume(4)"
        ]
    );
    compare_native_host(
        "handler-scopes",
        &module,
        "let mut h = ScriptedHost::new(); super::g0(&mut super::ControlRun::new(&mut h)).unwrap();",
        &host,
    );
}

#[test]
fn continuations_interleave_resumptions_and_io_in_both_engines() {
    let source = r#"(def run () () Unit
      (begin (drop (work "first")) (work "second")))
    (def work () ((path String)) Unit
      (choose (cont ((text String)) Unit
        (begin (eprint "resumed") (write-file path text)))))
    (def choose () ((k (Cont String Unit))) Unit
      (if (signal-pending) (forward k) (resume k (read-line))))
    (def forward () ((k (Cont String Unit))) Unit (resume k (read-file "source")))"#;
    let module = prepare(source).unwrap();
    assert_eq!(
        module.effect_scheme("forward").unwrap().to_string(),
        "(read-file (row 0))"
    );
    let mut host = ScriptedHost::new();
    module
        .invoke_with_host("run", &[], vec![], None, &mut host)
        .unwrap();
    assert_eq!(
        host.events
            .iter()
            .map(|(op, _)| op.as_str())
            .collect::<Vec<_>>(),
        [
            "Create(0)",
            "signal-pending",
            "read-file \"source\"",
            "Resume(0)",
            "eprint \"resumed\"",
            "write-file \"first\" \"A🌍B\"",
            "Create(1)",
            "signal-pending",
            "read-line",
            "Resume(1)",
            "eprint \"resumed\"",
            "write-file \"second\" \"hello\"",
        ]
    );
    assert_eq!(host.files["first"], "A🌍B".as_bytes());
    assert_eq!(host.files["second"], b"hello");
    compare_native_host(
        "resumption-order",
        &module,
        "let mut h = ScriptedHost::new(); super::g0(&mut super::ControlRun::new(&mut h)).unwrap();",
        &host,
    );
}

#[test]
fn reusable_callbacks_allocate_distinct_continuations_on_each_indirect_call() {
    let module = prepare(include_str!("../../examples/continuation-callbacks.risp")).unwrap();
    for (path, lines) in [("saved", 2), ("saved", 1), ("damaged", 2)] {
        let mut host = ScriptedHost::new();
        host.input.truncate(lines);
        let run = module.invoke_with_host(
            "main",
            &[],
            vec![risp_kernel::Value::String(path.into())],
            None,
            &mut host,
        );
        let succeeds = lines == 2 && path == "saved";
        if succeeds {
            assert_eq!(run.unwrap(), risp_kernel::Value::Unit);
        } else {
            assert_eq!(run.unwrap_err().kind, Kind::HostError);
        }
        let mut expected = vec![
            "Create(0)",
            "eprint \"opening\"",
            "read-line",
            "Create(1)",
            "Resume(1)",
            "print \"> hello\"",
            "read-line",
        ];
        let write = format!("write-file {path:?} \"> saved text\"");
        if lines == 2 {
            expected.extend(["Create(2)", "Resume(2)", "Resume(0)", &write]);
            let bytes: &[u8] = if succeeds { b"> saved text" } else { b"> " };
            assert_eq!(host.files[path], bytes);
        } else {
            assert!(!host.files.contains_key(path));
        }
        assert_eq!(
            host.events
                .iter()
                .map(|(op, _)| op.as_str())
                .collect::<Vec<_>>(),
            expected
        );
        assert_eq!(host.stdout, b"> hello\n");
        assert_eq!(host.stderr, b"opening\n");
        let invoke = format!(
            "let mut h = ScriptedHost::new(); h.input.truncate({lines}); \
             assert_eq!(super::g5({path:?}.into(), &mut super::ControlRun::new(&mut h)).is_ok(), {succeeds});"
        );
        compare_native_host("higher-order-continuations", &module, &invoke, &host);
    }
}

#[test]
fn indirect_forwarding_keeps_one_token_for_the_selected_reader() {
    let module = prepare(include_str!("../../examples/continuation-forward.risp")).unwrap();
    for (pending, source, output, read, text) in [
        (
            true,
            "source",
            "saved",
            "read-file \"source\"",
            Some("A🌍B"),
        ),
        (false, "source", "saved", "read-line", Some("hello")),
        (true, "missing", "saved", "read-file \"missing\"", None),
        (
            true,
            "source",
            "damaged",
            "read-file \"source\"",
            Some("A🌍B"),
        ),
    ] {
        let mut host = ScriptedHost::new();
        host.pending = pending;
        let result = module.invoke_with_host(
            "main",
            &[],
            vec![
                risp_kernel::Value::String(source.into()),
                risp_kernel::Value::String(output.into()),
            ],
            None,
            &mut host,
        );
        let success = text.is_some() && output != "damaged";
        if success {
            assert_eq!(result.unwrap(), risp_kernel::Value::Unit);
        } else {
            assert_eq!(result.unwrap_err().kind, Kind::HostError);
        }
        let mut expected = vec!["Create(0)".into(), "signal-pending".into(), read.into()];
        if let Some(text) = text {
            expected.push("Resume(0)".into());
            expected.push(format!("write-file {output:?} {text:?}"));
            let bytes = if success {
                text.as_bytes()
            } else {
                &text.as_bytes()[..2]
            };
            assert_eq!(host.files[output], bytes);
        } else {
            assert!(!host.files.contains_key(output));
        }
        assert_eq!(
            host.events
                .iter()
                .map(|(op, _)| op.as_str())
                .collect::<Vec<_>>(),
            expected
        );
        let invoke = format!(
            "let mut h = ScriptedHost::new(); h.pending = {pending}; \
             assert_eq!(super::g0({source:?}.into(), {output:?}.into(), \
             &mut super::ControlRun::new(&mut h)).is_ok(), {success});"
        );
        compare_native_host("indirect-forward", &module, &invoke, &host);
    }
}

#[test]
fn polymorphic_relay_agrees_on_two_answer_types_and_partial_file_effects() {
    let module = prepare(include_str!("../../examples/polymorphic-cps.risp")).unwrap();
    for (pending, eof, dest) in [
        (false, false, "saved"),
        (true, false, "saved"),
        (false, true, "saved"),
        (true, false, "damaged"),
    ] {
        let mut host = ScriptedHost::new();
        host.pending = pending;
        if eof {
            host.input.clear();
        }
        let result = module.invoke_with_host(
            "main",
            &[],
            vec![
                risp_kernel::Value::String("source".into()),
                risp_kernel::Value::String(dest.into()),
            ],
            None,
            &mut host,
        );
        let success = !eof && dest == "saved";
        if success {
            assert_eq!(result.unwrap(), risp_kernel::Value::Unit);
        } else {
            assert_eq!(result.unwrap_err().kind, Kind::HostError);
        }
        let (read, text) = if pending {
            ("read-file \"source\"", "A🌍B")
        } else {
            ("read-line", "hello")
        };
        let mut expected = vec!["signal-pending".into(), "Create(0)".into(), read.into()];
        if !eof {
            expected.extend(["Resume(0)".into(), format!("write-file {dest:?} {text:?}")]);
            let bytes = if success {
                text.as_bytes()
            } else {
                &text.as_bytes()[..2]
            };
            assert_eq!(host.files[dest], bytes);
        } else {
            assert!(!host.files.contains_key(dest));
        }
        if success {
            expected.extend(["Create(1)", "Resume(1)", "print \"saved: 1\""].map(str::to_owned));
        }
        assert_eq!(
            host.events
                .iter()
                .map(|(op, _)| op.as_str())
                .collect::<Vec<_>>(),
            expected
        );
        let invoke = format!("let mut h = ScriptedHost::new(); h.pending = {pending};
            if {eof} {{ h.input.clear(); }}
            assert_eq!(super::g0(\"source\".into(), {dest:?}.into(), &mut super::ControlRun::new(&mut h)).is_ok(), {success});");
        compare_native_host("polymorphic-forward", &module, &invoke, &host);
    }
}

#[test]
fn forwarding_through_two_callbacks_preserves_evaluation_order_and_token_identity() {
    let module = prepare(include_str!("../../conformance/continuation-chain.risp")).unwrap();
    let mut host = ScriptedHost::new();
    module
        .invoke_with_host("main", &[], vec![], None, &mut host)
        .unwrap();
    assert_eq!(
        host.events
            .iter()
            .map(|(op, _)| op.as_str())
            .collect::<Vec<_>>(),
        [
            "eprint \"select\"",
            "read-line",
            "Create(0)",
            "eprint \"callee\"",
            "eprint \"operand\"",
            "Create(1)",
            "Resume(1)",
            "Resume(0)",
            "print \"hello\""
        ],
    );
    compare_native_host(
        "indirect-forward-chain",
        &module,
        "let mut h = ScriptedHost::new(); super::g0(&mut super::ControlRun::new(&mut h)).unwrap();",
        &host,
    );
}

#[test]
fn host_failure_before_or_after_resume_preserves_the_same_prefix() {
    let source = r#"(def run () ((fail-early Bool)) Unit
      (deliver fail-early (cont ((text String)) Unit (write-file "damaged" text))))
    (def deliver () ((fail-early Bool) (k (Cont String Unit))) Unit
      (resume k (if fail-early (begin (write-file "damaged" "early") "ignored") "later")))"#;
    let module = prepare(source).unwrap();
    for (early, operations) in [
        (true, vec!["Create(0)", "write-file \"damaged\" \"early\""]),
        (
            false,
            vec!["Create(0)", "Resume(0)", "write-file \"damaged\" \"later\""],
        ),
    ] {
        let mut host = ScriptedHost::new();
        let err = module
            .invoke_with_host(
                "run",
                &[],
                vec![risp_kernel::Value::Bool(early)],
                None,
                &mut host,
            )
            .unwrap_err();
        assert_eq!(err.kind, Kind::HostError);
        assert_eq!(
            host.events
                .iter()
                .map(|(op, _)| op.as_str())
                .collect::<Vec<_>>(),
            operations
        );
        let invoke = format!("let mut h = ScriptedHost::new(); super::g0({early}, &mut super::ControlRun::new(&mut h)).unwrap_err();");
        compare_native_host("resumption-failure", &module, &invoke, &host);
    }
}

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
    rust.push_str("\nmod scripted {\nuse super::{HostIo, risp_host::ControlEvent};\n");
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
