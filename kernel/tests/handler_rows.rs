use risp_kernel::prepare;

#[test]
fn a_handler_replaces_only_the_operations_it_handles() {
    let program = prepare(include_str!("../../examples/handlers.risp")).unwrap();
    for (name, expected) in [
        ("greet", "(Log)"),
        ("console", "(print)"),
        ("save", "(write-file)"),
        ("quiet", "()"),
        ("welcome", "(Ask Log)"),
        ("main", "(print read-line)"),
    ] {
        assert_eq!(
            program.effect_scheme(name).unwrap().to_string(),
            expected,
            "{name}"
        );
    }
}

#[test]
fn malformed_operations_and_non_linear_clauses_are_rejected() {
    for body in [
        "(perform Missing.ask)",
        "(perform Log.log)",
        "(perform Log.log 7)",
        "(perform Log.missing 1)",
        "(handle (unit))",
        "(handle (unit) (Log.log (k) (resume k (unit))))",
        "(handle (unit) (Log.log (s k) (unit)))",
        "(handle (unit) (Log.log (s k) (resume k 1)))",
        "(handle (unit) (Log.log (s k) (begin (resume k (unit)) 1)))",
        "(handle (unit) (Log.log (s k) (begin (resume k (unit)) (resume k (unit)))))",
        "(handle (unit) (Log.log (s k) (if #t (resume k (unit)) (unit))))",
        "(handle (unit) (Log.log (k k) (resume k (unit))))",
        "(handle (unit) (Log.log (s k) (resume k (unit))) (Log.log (s j) (resume j (unit))))",
        "(handle (unit) (Log.log (s k) (invoke (lambda () Unit (resume k (unit))))))",
    ] {
        let src = format!("(effect Log (log (String) Unit)) (def test () () Unit {body})");
        assert!(prepare(&src).is_err(), "unexpectedly accepted {src}");
    }
    for src in [
        "(effect Log)",
        "(effect Log (get () Unit) (get () Unit))",
        "(effect Log (get () Unit)) (effect Log (set () Unit))",
        "(effect Log (get ((Cont Unit Unit)) Unit))",
        "(effect Log (get () Unknown))",
    ] {
        assert!(prepare(src).is_err(), "{src}");
    }
}

#[test]
fn handling_filters_only_the_immediate_stage_even_through_an_indirect_call() {
    let p = prepare(
        r#"
        (effect Log (log () Unit))
        (def greet () () Unit (perform Log.log))
        (def wrap () ((f (Fn () Unit))) Unit
          (handle (invoke f) (Log.log (k) (resume k (unit)))))
        (def indirect () () Unit
          (begin (let call (fn-val wrap)) (invoke call (fn-val greet))))
        (def delayed () () (Fn () Unit)
          (handle (fn-val greet) (Log.log (k) (resume k (unit)))))
        (def leak () () Unit (invoke (delayed)))
        (def both () ((f (Fn () Unit))) Unit
          (begin (drop (wrap f)) (invoke f)))
        (def partial () () Unit (both (fn-val greet)))
    "#,
    )
    .unwrap();
    assert_eq!(
        p.effect_scheme("wrap").unwrap().to_string(),
        "((without (row 0) Log.log))"
    );
    for name in ["indirect", "delayed"] {
        assert_eq!(p.effect_scheme(name).unwrap().to_string(), "()", "{name}");
    }
    assert_eq!(
        p.effect_scheme_at("delayed", 1).unwrap().to_string(),
        "(Log)"
    );
    assert_eq!(p.effect_scheme("both").unwrap().to_string(), "((row 0))");
    for name in ["leak", "partial"] {
        assert!(p.check_entry_effects(name).is_err());
    }
}

#[test]
fn handlers_survive_local_mutation_and_only_mask_specific_operations() {
    let p = prepare(
        r#"
        (effect Storage (get () U32) (put (U32) Unit))
        (def partial () () U32
          (handle (begin (perform Storage.put 4) (perform Storage.get))
            (Storage.get (k) (resume k 0))))
        (def run () () U32
          (handle (begin (let-mut x 0) (assign-root x 1) (partial))
            (Storage.put (n k) (resume k (unit)))))
    "#,
    )
    .unwrap();
    let open = p.effect_scheme("partial").unwrap();
    assert_eq!(open.custom.iter().collect::<Vec<_>>(), ["Storage.put"]);
    assert!(p
        .check_entry_effects("partial")
        .unwrap_err()
        .message
        .contains("Storage.put"));
    assert_eq!(p.effect_scheme("run").unwrap().to_string(), "()");
}

#[test]
fn forwarding_in_a_clause_reaches_the_outer_scope_and_ignores_dead_clauses() {
    let p = prepare(
        r#"
        (effect Log (log (String) Unit))
        (def forward () () Unit (handle (perform Log.log "v")
          (Log.log (s k) (begin (perform Log.log s) (resume k (unit))))))
        (def run () () Unit (handle (forward)
          (Log.log (s k) (begin (eprint s) (resume k (unit))))))
        (def dead () () Unit (handle (unit)
          (Log.log (s k) (begin (print s) (resume k (unit))))))
    "#,
    )
    .unwrap();
    assert_eq!(p.effect_scheme("forward").unwrap().to_string(), "(Log)");
    assert_eq!(p.effect_scheme("run").unwrap().to_string(), "(eprint)");
    assert_eq!(p.effect_scheme("dead").unwrap().to_string(), "()");
}

#[test]
fn unrelated_requests_do_not_block_generic_mutation_or_indirect_cps() {
    let p = prepare(
        r#"
        (effect Log (log (String) Unit))
        (def greet () () Unit (perform Log.log "hello"))
        (def overwrite ((A)) ((x A) (y A)) A
          (begin (let-mut cell x) (assign-root cell y) cell))
        (def ret () ((k (Cont U32 U32))) U32 (resume k 42))
        (def run () () U32
          (begin (let f (fn-val ret))
                 (invoke f (cont ((x U32)) U32 ((inst overwrite U32) 0 x)))))
    "#,
    )
    .unwrap();
    assert_eq!(
        p.invoke("run", &[], vec![]).unwrap(),
        risp_kernel::Value::U32(42)
    );
}
