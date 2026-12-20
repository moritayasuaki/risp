use risp_kernel::{prepare, Kind, Ready, RestrictedHost};

fn rows(program: &Ready, name: &str, expected: &[&str]) {
    for (stage, row) in expected.iter().enumerate() {
        assert_eq!(
            program.effect_scheme_at(name, stage).unwrap().to_string(),
            *row,
            "{name}, stage {stage}"
        );
    }
    assert!(program.effect_scheme_at(name, expected.len()).is_none());
}

#[test]
fn argument_rows_survive_passing_and_capturing_a_callback_in_a_reply() {
    let p = prepare(include_str!("../../examples/handler-callbacks.risp")).unwrap();
    rows(&p, "logger", &["()", "(print)"]);
    rows(&p, "main", &["(print)"]);

    let p = prepare(
        r#"
        (effect Dispatch (send ((Fn () Unit)) Unit))
        (def request () ((f (Fn () Unit))) Unit (perform Dispatch.send f))
        (def dispatch () ((cb (Fn () Unit))) Unit
          (handle (invoke (fn-val request) cb)
            (Dispatch.send (f k) (begin (drop (invoke f)) (resume k (unit))))))
        (def output () () Unit (print "output"))
        (def run () () Unit (dispatch (fn-val output)))
        (def silent () () Unit
          (handle (request (fn-val output))
            (Dispatch.send (f k) (resume k (unit)))))
        "#,
    )
    .unwrap();
    rows(&p, "request", &["(Dispatch)"]);
    rows(&p, "dispatch", &["((row 0))"]);
    rows(&p, "run", &["(print)"]);
    rows(&p, "silent", &["()"]);
}

#[test]
fn each_invocation_of_a_factory_reply_consumes_only_one_stage() {
    let p = prepare(
        r#"
        (effect Factory (get () (Fn () (Fn (String) Unit))))
        (def writer () ((path String)) (Fn () (Fn (String) Unit))
          (lambda () (Fn (String) Unit)
            (begin (eprint "open")
                   (lambda ((s String)) Unit (write-file path s)))))
        (def obtain () () (Fn () (Fn (String) Unit)) (perform Factory.get))
        (def build () ((cb (Fn () (Fn (String) Unit)))) (Fn () (Fn (String) Unit))
          (handle (obtain)
            (Factory.get (k) (begin (print "request") (resume k cb)))))
        (def make () () (Fn () (Fn (String) Unit)) (build (writer "out")))
        (def use () () Unit (invoke (invoke (make)) "data"))
        (def immediate () () Unit
          (handle (invoke (invoke (obtain)) "data")
            (Factory.get (k) (resume k (writer "out")))))
        "#,
    )
    .unwrap();
    rows(&p, "build", &["(print)", "((row 0))", "((row 0 1))"]);
    rows(&p, "make", &["(print)", "(eprint)", "(write-file)"]);
    rows(&p, "use", &["(print eprint write-file)"]);
    rows(&p, "immediate", &["(eprint write-file)"]);
}

#[test]
fn payload_callbacks_leave_the_entire_group_but_reply_callbacks_reenter_it() {
    let p = prepare(
        r#"
        (effect E (send ((Fn () Unit)) Unit) (get () (Fn () Unit)) (other () Unit))
        (def request () () Unit (perform E.other))
        (def open () () Unit
          (handle (begin (write-file "blocked" "before") (perform E.send (fn-val request)))
            (E.send (f k) (begin (drop (invoke f)) (resume k (unit))))
            (E.other (k) (begin (print "inner") (resume k (unit))))))
        (def closed () () Unit
          (handle (open) (E.other (k) (begin (eprint "outer") (resume k (unit))))))
        (def immediate () () Unit
          (handle (invoke (perform E.get))
            (E.get (k) (resume k (fn-val request)))
            (E.other (k) (begin (print "inner") (resume k (unit))))))
        (def escape () () (Fn () Unit)
          (handle (perform E.get)
            (E.get (k) (resume k (fn-val request)))
            (E.other (k) (begin (print "inner") (resume k (unit))))))
        (def leak () () Unit (invoke (escape)))
        "#,
    )
    .unwrap();
    rows(&p, "open", &["(write-file E)"]);
    rows(&p, "closed", &["(eprint write-file)"]);
    rows(&p, "immediate", &["(print)"]);
    rows(&p, "escape", &["()", "(E)"]);
    let mut host = RestrictedHost::new(&[], &[], false).unwrap();
    for name in ["open", "leak"] {
        let err = p
            .invoke_with_host(name, &[], vec![], None, &mut host)
            .unwrap_err();
        assert_eq!(err.kind, Kind::StaticError);
        assert!(err.message.contains("E.other"));
        assert!(
            host.take_denial().is_none(),
            "preflight must precede writes"
        );
    }
}

#[test]
fn callbacks_in_aggregate_payloads_and_replies_are_traced() {
    let p = prepare(
        r#"
        (effect Batch (get ((Pair U32 (Fn () Unit))) (List (Fn () Unit))))
        (def output () () Unit (print "hello"))
        (def skip () () Unit (unit))
        (def run () () Unit
          (handle
            (invoke (list-get-or (perform Batch.get (pair 7 (fn-val output))) 0 (fn-val skip)))
            (Batch.get (p k) (resume k (list (Fn () Unit) (field p 1))))))
        "#,
    )
    .unwrap();
    rows(&p, "run", &["(print)"]);
}

#[test]
fn deferred_maps_run_outside_the_group_and_can_invoke_the_completed_answer() {
    let p = prepare(
        r#"
        (effect E (tick () Unit) (log () Unit))
        (def output () () Unit (perform E.log))
        (def wrap () () (Fn () Unit)
          (handle (begin (perform E.tick) (fn-val output))
            (E.tick (k)
              (begin (let answer (resume k (unit))) (drop (invoke answer)) answer))
            (E.log (k) (begin (print "inner") (resume k (unit))))))
        (def run () () (Fn () Unit)
          (handle (wrap) (E.log (k) (begin (eprint "outer") (resume k (unit))))))
        "#,
    )
    .unwrap();
    rows(&p, "wrap", &["(E)", "(E)"]);
    rows(&p, "run", &["(eprint)", "(E)"]);
    assert!(p.check_entry_effects("wrap").is_err());
    p.check_entry_effects("run").unwrap();
}

#[test]
fn independent_captured_replies_do_not_pollute_each_other() {
    let p = prepare(
        r#"
        (effect E (get () (Fn () Unit)) (other () Unit))
        (def open () () Unit (perform E.other))
        (def output () () Unit (print "ok"))
        (def factory () ((cb (Fn () Unit))) (Fn () Unit)
          (handle (perform E.get)
            (E.get (k) (resume k (lambda () Unit (invoke cb))))))
        (def run () () Unit
          (begin
            (drop (factory (fn-val open)))
            (invoke (factory (fn-val output)))))
        (def replace () ((mut cb (Fn () Unit))) Unit
          (begin (assign-root cb (fn-val open)) (invoke cb)))
        (def leak () () Unit (replace (factory (fn-val output))))
        (def read-callback () ((shared f (Fn () Unit))) Unit (invoke (load f)))
        (def by-reference () () Unit
          (begin
            (let-mut cell (factory (fn-val output)))
            (borrow slot unique cell)
            (write-ref slot (fn-val open))
            (read-callback (share cell))))
        (def closed () () Unit
          (handle (by-reference) (E.other (k) (begin (eprint "caught") (resume k (unit))))))
        "#,
    )
    .unwrap();
    rows(&p, "run", &["(print)"]);
    p.check_entry_effects("run").unwrap();
    rows(&p, "leak", &["(print E)"]);
    rows(&p, "by-reference", &["(print E)"]);
    rows(&p, "closed", &["(print eprint)"]);
    assert!(p.check_entry_effects("leak").is_err());
}

#[test]
fn a_single_answer_map_does_not_invoke_its_own_returned_callback() {
    let p = prepare(
        r#"
        (effect E (tick () Unit) (log () Unit))
        (def open () () Unit (perform E.log))
        (def output () () Unit (print "answer"))
        (def choose () () (Fn () Unit)
          (handle (begin (perform E.tick) (fn-val output))
            (E.tick (k)
              (begin (let answer (resume k (unit))) (drop (invoke answer)) (fn-val open)))))
        (def discard () () Unit (begin (drop (choose)) (unit)))
        (def use () () Unit (invoke (choose)))
        (def twice () () (Fn () Unit)
          (handle (begin (perform E.tick) (perform E.tick) (fn-val output))
            (E.tick (k)
              (begin (let answer (resume k (unit))) (drop (invoke answer)) (fn-val open)))))
        "#,
    )
    .unwrap();
    rows(&p, "choose", &["(print)", "(E)"]);
    rows(&p, "discard", &["(print)"]);
    p.check_entry_effects("discard").unwrap();
    assert!(p.check_entry_effects("use").is_err());
    // The second installed map returns open, which the earlier map invokes.
    assert_eq!(p.effect_scheme("twice").unwrap().to_string(), "(print E)");
    assert!(p.check_entry_effects("twice").is_err());
}
