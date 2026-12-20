use risp_kernel::{prepare, ControlEvent, HostIo, Kind, Value};
use std::io;

#[derive(Default)]
struct Host(Vec<String>);

impl HostIo for Host {
    fn control_event(&mut self, event: ControlEvent) {
        self.0.push(format!("{event:?}"));
    }
    fn print(&mut self, text: &str) -> io::Result<()> {
        self.0.push(format!("out:{text}"));
        Ok(())
    }
    fn write_file(&mut self, path: &str, text: &str) -> io::Result<()> {
        self.0.push(format!("write:{path}:{text}"));
        Ok(())
    }
    fn read_line(&mut self) -> io::Result<String> {
        self.0.push("in".into());
        Err(io::ErrorKind::UnexpectedEof.into())
    }
    fn eprint(&mut self, _: &str) -> io::Result<()> {
        panic!("unexpected stderr")
    }
    fn read_file(&mut self, _: &str) -> io::Result<String> {
        panic!("unexpected read")
    }
    fn signal_pending(&mut self) -> io::Result<bool> {
        panic!("unexpected signal poll")
    }
}

#[test]
fn the_same_handler_serves_each_dynamic_call_with_a_fresh_continuation() {
    let program = prepare(
        r#"
        (effect Log (log (String) Unit))
        (def say () ((message String)) Unit (perform Log.log message))
        (def run () ((path String)) U32
          (handle
            (begin (drop (say "one")) (drop (invoke (fn-val say) "二")) 42)
            (Log.log (text k) (begin (write-file path text) (resume k (unit))))))
        "#,
    )
    .unwrap();
    let mut host = Host::default();
    let result = program
        .invoke_with_host(
            "run",
            &[],
            vec![Value::String("log".into())],
            None,
            &mut host,
        )
        .unwrap();
    assert_eq!(result, Value::U32(42));
    assert_eq!(
        host.0,
        [
            "Create(0)",
            "write:log:one",
            "Resume(0)",
            "Create(1)",
            "write:log:二",
            "Resume(1)"
        ]
    );
}

#[test]
fn a_clause_can_forward_to_the_outer_handler_then_resume_under_the_inner_one() {
    let program = prepare(
        r#"
        (effect Read (get () U32))
        (def run () () U32
          (handle
            (add
              (handle (add (perform Read.get) (perform Read.get))
                (Read.get (k) (resume k (add 1 (perform Read.get)))))
              (perform Read.get))
            (Read.get (k) (resume k 10))))
        "#,
    )
    .unwrap();
    let mut host = Host::default();
    assert_eq!(
        program
            .invoke_with_host("run", &[], vec![], Some(1000), &mut host)
            .unwrap(),
        Value::U32(32)
    );
    assert_eq!(
        host.0,
        [
            "Create(0)",
            "Create(1)",
            "Resume(1)",
            "Resume(0)",
            "Create(2)",
            "Create(3)",
            "Resume(3)",
            "Resume(2)",
            "Create(4)",
            "Resume(4)"
        ]
    );
}

#[test]
fn escaped_closures_use_the_handler_at_invocation() {
    let program = prepare(
        r#"
        (effect Read (get () U32))
        (def later () ((base U32)) (Fn () U32)
          (handle (lambda () U32 (add base (perform Read.get)))
            (Read.get (k) (resume k 10))))
        (def run () () U32
          (handle (invoke (later 3))
            (Read.get (k) (resume k 4))))
        "#,
    )
    .unwrap();
    assert_eq!(program.invoke("run", &[], vec![]).unwrap(), Value::U32(7));
}

#[test]
fn dispatch_hides_the_whole_group_and_inner_scopes_until_resume() {
    let program = prepare(
        r#"
        (effect Calc (plus (U32 U32) U32) (get () U32))
        (effect Extra (value () U32))
        (def run () () U32
          (handle
            (handle
              (handle
                (add (perform Calc.plus 2 3) (perform Extra.value))
                (Extra.value (k) (resume k 8)))
              (Calc.plus (x y k)
                (resume k (add (add x y) (add (perform Calc.get) (perform Extra.value)))))
              (Calc.get (k) (resume k 100)))
            (Calc.plus (x y k) (resume k 200))
            (Calc.get (k) (resume k 10))
            (Extra.value (k) (resume k 20))))
        "#,
    )
    .unwrap();
    assert_eq!(program.invoke("run", &[], vec![]).unwrap(), Value::U32(43));
}

#[test]
fn evaluate_arguments_before_allocating_and_forward_the_original_continuation() {
    let program = prepare(
        r#"
        (effect Calc (plus (U32 U32) U32))
        (def deliver () ((x U32) (k (Cont U32 U32))) U32 (resume k x))
        (def run () () U32
          (handle
            (add 10 (perform Calc.plus (begin (print "left") 2) (begin (print "right") 3)))
            (Calc.plus (x y k) (invoke (fn-val deliver) (add x y) k))))
        "#,
    )
    .unwrap();
    let mut host = Host::default();
    assert_eq!(
        program
            .invoke_with_host("run", &[], vec![], None, &mut host)
            .unwrap(),
        Value::U32(15)
    );
    assert_eq!(host.0, ["out:left", "out:right", "Create(0)", "Resume(0)"]);
}

#[test]
fn an_open_entry_is_rejected_before_its_first_host_request() {
    let program = prepare(
        r#"
        (effect Ask (ask (String) String))
        (def open-request () () String (begin (print "blocked") (perform Ask.ask "name")))
        "#,
    )
    .unwrap();
    let mut host = Host::default();
    assert_eq!(
        program
            .invoke_with_host("open-request", &[], vec![], None, &mut host)
            .unwrap_err()
            .kind,
        Kind::StaticError
    );
    assert!(host.0.is_empty());
}

#[test]
fn a_failed_argument_creates_no_token_and_a_failed_clause_never_resumes() {
    let program = prepare(
        r#"
        (effect Ask (ask (String) String))
        (def argument () () Unit
          (handle (print (perform Ask.ask (read-line)))
            (Ask.ask (prompt k) (resume k prompt))))
        (def fail () () Unit
          (handle (print (perform Ask.ask "name"))
            (Ask.ask (prompt k) (begin (print prompt) (resume k (read-line))))))
        (def success () () Unit
          (handle (print (perform Ask.ask "name"))
            (Ask.ask (prompt k) (resume k "Ada"))))
        "#,
    )
    .unwrap();
    let mut host = Host::default();
    assert_eq!(
        program
            .invoke_with_host("argument", &[], vec![], None, &mut host)
            .unwrap_err()
            .kind,
        Kind::HostError
    );
    assert_eq!(host.0, ["in"]);
    host.0.clear();
    assert_eq!(
        program
            .invoke_with_host("fail", &[], vec![], None, &mut host)
            .unwrap_err()
            .kind,
        Kind::HostError
    );
    assert_eq!(host.0, ["Create(0)", "out:name", "in"]);
    host.0.clear();
    program
        .invoke_with_host("success", &[], vec![], None, &mut host)
        .unwrap();
    assert_eq!(host.0, ["Create(0)", "Resume(0)", "out:Ada"]);
}
