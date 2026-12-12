use risp_kernel::{prepare, ControlEvent, HostIo, Kind, Value};
use std::collections::VecDeque;
use std::io;

#[derive(Default)]
struct TestHost {
    events: Vec<String>,
    lines: VecDeque<String>,
}

impl HostIo for TestHost {
    fn control_event(&mut self, event: ControlEvent) {
        self.events.push(format!("{event:?}"));
    }
    fn print(&mut self, s: &str) -> io::Result<()> {
        self.events.push(format!("out:{s}"));
        Ok(())
    }
    fn eprint(&mut self, s: &str) -> io::Result<()> {
        self.events.push(format!("err:{s}"));
        Ok(())
    }
    fn read_line(&mut self) -> io::Result<String> {
        self.events.push("in".into());
        self.lines
            .pop_front()
            .ok_or(io::ErrorKind::UnexpectedEof.into())
    }
    fn read_file(&mut self, path: &str) -> io::Result<String> {
        self.events.push(format!("read:{path}"));
        Ok("contents".into())
    }
    fn write_file(&mut self, path: &str, text: &str) -> io::Result<()> {
        self.events.push(format!("write:{path}:{text}"));
        Ok(())
    }
    fn signal_pending(&mut self) -> io::Result<bool> {
        self.events.push("poll".into());
        Ok(true)
    }
}

#[test]
fn evaluates_host_effects_in_source_order_after_validation() {
    let m = prepare(
        r#"
        (def run () () Bool
          (begin (drop (print "Hello, world!")) (drop (eprint (read-line)))
                 (drop (write-file (read-line) (read-file (read-line))))
                 (signal-pending)))
    "#,
    )
    .unwrap();
    let mut host = TestHost {
        lines: ["error", "output", "input"].map(str::to_owned).into(),
        ..TestHost::default()
    };
    let bad = m.invoke_with_host("run", &[], vec![Value::Unit], None, &mut host);
    assert_eq!(bad.unwrap_err().kind, Kind::InterfaceError);
    assert_eq!(
        m.invoke_with_host("run", &[], vec![], Some(0), &mut host)
            .unwrap_err()
            .kind,
        Kind::Limit
    );
    assert!(host.events.is_empty());
    assert_eq!(
        m.invoke_with_host("run", &[], vec![], None, &mut host)
            .unwrap(),
        Value::Bool(true)
    );
    assert_eq!(
        host.events,
        [
            "out:Hello, world!",
            "in",
            "err:error",
            "in",
            "in",
            "read:input",
            "write:output:contents",
            "poll"
        ]
    );
}

#[test]
fn host_failure_reports_operation_offset_and_stops_before_next_effect() {
    let source = "(def run () () Unit (begin (drop (read-line)) (print \"unexpected\")))";
    let m = prepare(source).unwrap();
    let mut host = TestHost::default();
    let e = m
        .invoke_with_host("run", &[], vec![], None, &mut host)
        .unwrap_err();
    assert_eq!(e.kind, Kind::HostError);
    assert_eq!(e.offset, source.find("(read-line)").unwrap());
    assert!(e.message.contains("read-line"));
    assert_eq!(host.events, ["in"]);
}

#[test]
fn next_line_keeps_empty_lines_and_encodes_normal_eof() {
    let m = prepare("(def next () () (Pair Bool String) (next-line))").unwrap();
    let mut host = TestHost {
        lines: ["", "last"].map(str::to_owned).into(),
        ..TestHost::default()
    };
    for (present, text) in [(true, ""), (true, "last"), (false, ""), (false, "")] {
        assert_eq!(
            m.invoke_with_host("next", &[], vec![], None, &mut host)
                .unwrap(),
            Value::Pair(
                Box::new(Value::Bool(present)),
                Box::new(Value::String(text.into()))
            ),
        );
    }
}

#[test]
fn embedders_can_recover_from_unsupported_filesystem_capabilities() {
    let mut host = TestHost::default();
    for (op, args, payload) in [
        ("copy-file", r#""a" "b""#, "Unit"),
        ("rename-path", r#""a" "b""#, "Unit"),
        ("remove-file", r#""a""#, "Unit"),
        ("make-dir", r#""a""#, "Unit"),
        ("remove-dir", r#""a""#, "Unit"),
        ("glob", r#""." "*.txt""#, "(List String)"),
    ] {
        let source = format!(
            "(def attempt () () (Pair Bool (Pair {payload} String)) (try-{op} {args}))\n\
             (def strict () () {payload} ({op} {args}))"
        );
        let m = prepare(&source).unwrap();
        for entry in ["attempt", "strict"] {
            assert_eq!(
                m.effect_scheme(entry).unwrap().to_string(),
                format!("({op})")
            );
        }
        let err = m
            .invoke_with_host("strict", &[], vec![], None, &mut host)
            .unwrap_err();
        assert_eq!(err.kind, Kind::HostError);
        assert!(err.message.starts_with(&format!("{op}: ")));
        let Value::Pair(ok, outcome) = m
            .invoke_with_host("attempt", &[], vec![], None, &mut host)
            .unwrap()
        else {
            panic!("missing outcome")
        };
        let Value::Pair(value, diagnostic) = *outcome else {
            panic!("missing diagnostic")
        };
        assert_eq!(*ok, Value::Bool(false));
        assert_eq!(
            *value,
            if op == "glob" {
                Value::List(vec![])
            } else {
                Value::Unit
            }
        );
        assert!(matches!(*diagnostic, Value::String(ref message) if !message.is_empty()));
    }
    assert!(host.events.is_empty());
}

#[test]
fn binary_copy_overwrites_exactly_and_preserves_aliases_on_error() {
    use risp_kernel::ProcessHost;
    use std::fs;

    struct Scratch(std::path::PathBuf);
    impl Drop for Scratch {
        fn drop(&mut self) {
            let _ = fs::remove_dir_all(&self.0);
        }
    }
    let dir = std::env::temp_dir().join(format!("risp-copy-{}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let dir = Scratch(dir);
    let source = dir.0.join("source");
    let target = dir.0.join("target");
    let src = source.to_str().unwrap();
    let dst = target.to_str().unwrap();
    let bytes = [0x00, 0xff, 0xf1, 0x0a];
    fs::write(&source, bytes).unwrap();
    fs::write(&target, [0x62; 200]).unwrap();
    let mut host = ProcessHost::default();
    host.copy_file(src, dst).unwrap();
    assert_eq!(fs::read(&target).unwrap(), bytes);
    assert!(host.copy_file(dir.0.to_str().unwrap(), dst).is_err());
    assert_eq!(fs::read(&target).unwrap(), bytes);
    #[cfg(any(unix, windows))]
    {
        assert!(host.copy_file(src, src).is_err());
        let alias = dir.0.join("hardlink");
        fs::hard_link(&source, &alias).unwrap();
        assert!(host.copy_file(src, alias.to_str().unwrap()).is_err());
    }
    #[cfg(unix)]
    {
        let link = dir.0.join("symlink");
        std::os::unix::fs::symlink(&source, &link).unwrap();
        assert!(host.copy_file(src, link.to_str().unwrap()).is_err());
    }
    assert_eq!(fs::read(&source).unwrap(), bytes);
}

#[test]
fn continuation_ids_survive_nested_allocations_and_argument_failures() {
    let source = r#"
        (def inner () ((k (Cont String String))) String (resume k (read-line)))
        (def outer () ((k (Cont String Unit))) Unit
          (resume k (inner (cont ((text String)) String text))))
        (def run () ((dest String)) Unit
          (outer (cont ((line String)) Unit (write-file dest line))))"#;
    let program = prepare(source).unwrap();
    for input in [None, Some("λ")] {
        let mut host = TestHost::default();
        host.lines.extend(input.map(str::to_owned));
        let result = program.invoke_with_host(
            "run",
            &[],
            vec![Value::String("log".into())],
            None,
            &mut host,
        );
        if input.is_some() {
            assert_eq!(result.unwrap(), Value::Unit);
            assert_eq!(
                host.events,
                [
                    "Create(0)",
                    "Create(1)",
                    "in",
                    "Resume(1)",
                    "Resume(0)",
                    "write:log:λ"
                ]
            );
        } else {
            assert_eq!(result.unwrap_err().kind, Kind::HostError);
            assert_eq!(host.events, ["Create(0)", "Create(1)", "in"]);
        }
    }
}

#[test]
fn nested_let_ok_returns_to_its_block_and_still_delivers_the_error_once() {
    let source = r#"
        (def deliver () ((k (Cont (Result U32) (Result U32)))) (Result U32)
          (begin
            (for-each n (list U32 1)
              (begin (drop (begin (let-ok ignored (err U32 "loop")) (ok n))) (unit)))
            (resume k (begin (let-ok x (err U32 "input")) (ok x)))))
        (def run () () (Result U32)
          (deliver (cont ((value (Result U32))) (Result U32) value)))"#;
    let program = prepare(source).unwrap();
    let mut host = TestHost::default();
    assert_eq!(
        program
            .invoke_with_host("run", &[], vec![], None, &mut host)
            .unwrap(),
        Value::Failure("input".into())
    );
    assert_eq!(host.events, ["Create(0)", "Resume(0)"]);
}
