use risp_interpreter::{analyze, prepare, Datum, Kind, Value};

fn listings(text: &str) -> impl Iterator<Item = &str> {
    text.split("```lisp\n")
        .skip(1)
        .map(|s| s.split_once("\n```").unwrap().0)
}
fn w(n: u32) -> Value {
    Value::U32(n)
}

#[test]
fn prepared_metadata_matches_the_written_comparison_image() {
    for source in [
        include_str!("../../lf/return-proof.risp"),
        "(staged 1 (base) (emit f () U32 (if #t (lift U32 1) (lift U32 2))))",
    ] {
        let ready = prepare(source).unwrap();
        assert_eq!(
            ready.emit_metadata().unwrap(),
            risp_compiler::comparison_image(source).unwrap()
        );
    }
    for (source, kind) in [
        ("(staged 1 (base))", Kind::FrontError),
        (
            "(staged 129 (base) (emit f () U32 (lift U32 1)))",
            Kind::Limit,
        ),
    ] {
        assert_eq!(
            risp_compiler::comparison_image(source).unwrap_err().kind,
            kind
        );
        assert_eq!(prepare(source).unwrap_err().kind, kind);
    }
}

fn cons(h: Datum, t: Datum) -> Datum {
    Datum::Cons(Box::new(h), Box::new(t))
}
#[test]
fn published_modules_and_residuals() {
    let spec = include_str!("../../spec/risp-kernel-spec.md");
    let mut counts = [0; 3];
    for s in listings(spec) {
        let label = s.lines().next().unwrap();
        if label.starts_with(";; staged-accept") {
            counts[0] += 1;
            let ready = prepare(s).unwrap();
            let expected = match label.split_once("result ").unwrap().1.trim() {
                "(quote (splice () Bool missing))" => {
                    Value::Datum(["splice", "", "Bool", "missing"].iter().rev().fold(
                        Datum::Nil,
                        |t, s| {
                            cons(
                                if s.is_empty() {
                                    Datum::Nil
                                } else {
                                    Datum::Sym(s.to_string())
                                },
                                t,
                            )
                        },
                    ))
                }
                n => w(n.parse().unwrap()),
            };
            assert_eq!(
                ready.invoke("run", &[], vec![]).unwrap(),
                expected,
                "{label}"
            );
            let rechecked = prepare(ready.residual()).unwrap();
            assert_eq!(rechecked.invoke("run", &[], vec![]).unwrap(), expected);
            for private in rechecked
                .public_names()
                .iter()
                .filter(|n| !ready.public_names().contains(n))
            {
                assert_eq!(
                    ready.invoke(private, &[], vec![]).unwrap_err().kind,
                    Kind::InterfaceError
                );
                assert_eq!(
                    ready.emit_call(private, &[], &[]).unwrap_err().kind,
                    Kind::InterfaceError
                );
            }
        } else if label.starts_with(";; staged-reject") {
            counts[1] += 1;
            assert_eq!(prepare(s).unwrap_err().kind, Kind::StaticError, "{label}");
        } else if label.starts_with(";; stage-scope-error") {
            counts[2] += 1;
            assert_eq!(prepare(s).unwrap_err().kind, Kind::FrontError, "{label}");
        }
    }
    assert_eq!(counts, [6, 4, 2]);
}

#[test]
fn depth_and_specialization() {
    for depth in 1..=5 {
        for count in [0, 1, 4, 7] {
            let mut generator = format!(
                "(fold-u32 {count} (prev (Code (U32) U32) (code ((x U32)) U32 x))
               (code ((x U32)) U32 (add 1 (splice (U32) U32 prev x))))"
            );
            let mut ty = "(Code (U32) U32)".to_string();
            for _ in 1..depth {
                generator = format!("(code () {ty} {generator})");
                ty = format!("(Code () {ty})");
            }
            let ready = prepare(&format!(
                "(staged {depth} (base) (emit bump (U32) U32 {generator}))"
            ))
            .unwrap();
            assert_eq!(
                ready.invoke("bump", &[], vec![w(u32::MAX)]).unwrap(),
                w(u32::MAX.wrapping_add(count))
            );
        }
    }
}
#[test]
fn staged_borrowing_stdlib_and_typed_host_calls() {
    let text = include_str!("../../spec/risp-interpreter-spec.md");
    let source = listings(text).find(|s| s.starts_with("(staged 1")).unwrap();
    let ready = prepare(source).unwrap();
    assert_eq!(ready.public_names(), ["is-cons", "classify"]);
    let atoms = vec![
        Datum::Nil,
        Datum::Num(7),
        Datum::Bool(false),
        Datum::Sym("x".into()),
    ];
    let mut trees = atoms.clone();
    for _ in 0..2 {
        let previous = trees;
        trees = atoms.clone();
        for a in &previous {
            for b in &previous {
                trees.push(cons(a.clone(), b.clone()))
            }
        }
    }
    assert_eq!(trees.len(), 404);
    for d in trees {
        let tag = matches!(d, Datum::Cons(..));
        assert_eq!(
            ready
                .invoke("classify", &[], vec![Value::Datum(d.clone())])
                .unwrap(),
            Value::Pair(Box::new(Value::Bool(tag)), Box::new(Value::Datum(d)))
        );
    }
    let lib = include_str!("../../stdlib/core.risp");
    let module = format!(
        "(staged 1 (base {lib}) (emit keep (Datum) (Pair U32 Datum)
        (code ((xs Datum)) (Pair U32 Datum) (pair (spine (share xs)) xs))))"
    );
    let tree = Value::Datum(cons(Datum::Nil, Datum::Sym("improper".into())));
    assert_eq!(
        prepare(&module)
            .unwrap()
            .invoke("keep", &[], vec![tree.clone()])
            .unwrap(),
        Value::Pair(Box::new(w(1)), Box::new(tree))
    );
}
#[test]
fn staged_lf_replay_is_on_the_actual_wrapper() {
    let make = |claim, k| {
        format!(
            "(lf (theorem inc-at-41 (Returns (core inc) 41 {claim}) (by-run inc 41 {k})))
      (staged 1 (base) (emit inc (U32) U32 (code ((x U32)) U32 (add x 1))))"
        )
    };
    for k in [4, 5, 32] {
        assert_eq!(
            prepare(&make(42, k))
                .unwrap()
                .invoke("inc", &[], vec![w(41)])
                .unwrap(),
            w(42)
        )
    }
    for (claim, k) in [(43, 32), (42, 3), (42, 0)] {
        assert_eq!(
            prepare(&make(claim, k)).unwrap_err().kind,
            Kind::StaticError
        )
    }
}
#[test]
fn static_checks_precede_build_and_visibility() {
    let huge =
        "(staged 1 (base) (emit f () U32 (fold-u32 4294967295 (a (Code () U32) (lift U32 0)) a)))";
    assert_eq!(analyze(huge).unwrap(), ["f"]);
    assert_eq!(
        prepare(&huge.replace(" a)))", " (code () U32 #f))))"))
            .unwrap_err()
            .kind,
        Kind::StaticError
    );
    for s in [
        "(staged 1 (base) (emit yes () U32 (if #t (lift Bool 1) unbound)))",
        "(staged 1 (base) (emit f () U32 (code () U32 (begin (let emit U32 1) emit))))",
        "(staged 1 (base (def run () ((lift U32)) U32 lift)) (emit f () U32 (lift U32 0)))",
    ] {
        assert_eq!(prepare(s).unwrap_err().kind, Kind::FrontError, "{s}");
    }
}

#[test]
fn generated_calls_have_splice_and_producer_origins() {
    let s = "(staged 2 (base) (emit f () U32 (code () (Code () U32)
        (code () U32 (splice () U32 (lift U32 4))))))";
    let p = prepare(s).unwrap();
    let helper = p.origins().iter().find(|o| o.kind == "template").unwrap();
    let lift = p.origins().iter().find(|o| o.kind == "lift").unwrap();
    assert_eq!(&s[lift.start..lift.end], "(lift U32 4)");
    assert!(s[helper.start..helper.end].starts_with("(code () U32"));
    let (name, start, end) = &helper.calls[0];
    assert_eq!(&s[*start..*end], "(splice () U32 (lift U32 4))");
    assert_eq!(name, &lift.name);
}

#[test]
fn flat_quotes_use_finite_worklists_for_datum_transfer_and_encoding() {
    let width = 20_000;
    let src = format!("(def data () () Datum (quote ({})))", "0 ".repeat(width));
    let ready = prepare(&src).unwrap();
    let tree = ready.invoke("data", &[], vec![]).unwrap();
    assert_eq!(tree.clone(), tree);
    assert_eq!(
        risp_interpreter::host::encode(&tree)
            .unwrap()
            .matches("(cons ")
            .count(),
        width
    );
}

#[test]
fn unresolved_lf_names_take_precedence_over_typing() {
    for program in [
        "(lf (theorem t Word (app 0 missing)))",
        "(lf (theorem t Word (app 0 (nonsense))))",
        "(lf (theorem t Word (app 0 1))) (lf (rule bad (Pi (x Missing) Word)))",
        "(lf (theorem t Word (lam x (by-run missing 0 0))))",
    ] {
        assert_eq!(
            prepare(program).unwrap_err().kind,
            Kind::FrontError,
            "{program}"
        );
    }
    assert_eq!(
        prepare("(lf (theorem t Word (app 0 1)))").unwrap_err().kind,
        Kind::StaticError
    );
}

#[test]
fn scalar_literals_are_available_in_residual_code() {
    let source = "(staged 1 (base) (emit f () I64 (code () I64 (i64-add -2 +5))))";
    let ready = prepare(source).unwrap();
    assert_eq!(ready.invoke("f", &[], vec![]).unwrap(), Value::I64(3));
    assert_eq!(
        ready.emit_metadata().unwrap(),
        risp_compiler::comparison_image(source).unwrap()
    );
    for source in [
        "(staged 1 (base) (emit f () U32 (lift U32 +1)))",
        "(staged +1 (base) (emit f () U32 (lift U32 0)))",
        "(lf (theorem x Word +1))",
    ] {
        assert!(prepare(source).is_err(), "{source}");
    }
}

#[test]
fn every_cps_template_must_discharge_its_uninstantiated_continuation() {
    let source = "(staged 1 (base)
      (emit deliver ((Cont U32 U32)) U32
        (if #t (code ((k (Cont U32 U32))) U32 (resume k 1))
               (code ((k (Cont U32 U32))) U32 (resume k 2)))))";
    assert_eq!(analyze(source).unwrap(), ["deliver"]);
    let ready = prepare(source).unwrap();
    assert!(ready.control_certificate().contains("\"deliver\""));
    for body in [
        "2",
        "(add 1 (resume k 2))",
        "(begin (drop (resume k 1)) (resume k 2))",
    ] {
        let bad = source.replace("(resume k 2)", body);
        assert_eq!(analyze(&bad).unwrap_err().kind, Kind::StaticError);
        assert_eq!(prepare(&bad).unwrap_err().kind, Kind::StaticError);
    }
}

#[test]
fn contextual_and_kernel_envelopes_share_the_preparation_boundary() {
    let source = "(contextual (phases 1) (base)
        (emit inc (U32) U32 (box ((x U32)) U32 (add x 1))))
        (lf (theorem inc-at-41 (Returns (core inc) 41 42) (by-run inc 41 32)))";
    let staged = source
        .replace("contextual (phases 1)", "staged 1")
        .replace("(box ", "(code ");
    let ready = prepare(source).unwrap();
    assert_eq!(analyze(source).unwrap(), ["inc"]);
    assert_eq!(ready.residual(), prepare(&staged).unwrap().residual());
    assert_eq!(ready.invoke("inc", &[], vec![w(41)]).unwrap(), w(42));
    assert_eq!(
        ready.emit_metadata().unwrap(),
        risp_interpreter::comparison_image(source).unwrap()
    );
    let hidden = ready
        .origins()
        .iter()
        .find(|o| o.kind == "template")
        .unwrap();
    assert_eq!(
        &source[hidden.start..hidden.end],
        "(box ((x U32)) U32 (add x 1))"
    );
    assert_eq!(
        ready
            .invoke(&hidden.name, &[], vec![w(0)])
            .unwrap_err()
            .kind,
        Kind::InterfaceError
    );
    let false_claim = source.replace("41 42", "41 43");
    assert_eq!(analyze(&false_claim).unwrap(), ["inc"]);
    let err = prepare(&false_claim).unwrap_err();
    assert_eq!(err.kind, Kind::StaticError);
    assert!(err.offset >= source.find("(lf ").unwrap());
    let mixed = format!("(def other () () U32 0)\n{source}");
    assert_eq!(prepare(&mixed).unwrap_err().kind, Kind::FrontError);
}

#[test]
fn compact_contexts_are_checked_before_execution() {
    let program = include_str!("../../compiler/examples/open-code.risp");
    let ready = prepare(program).unwrap();
    assert_eq!(ready.public_names(), ["advance"]);
    assert_eq!(ready.invoke("advance", &[], vec![w(39)]).unwrap(), w(42));
    let bad = "(contextual (phases 1) (base)
        (emit answer () U32 (if #t (lift U32 42) (box () U32 #f))))";
    assert_eq!(analyze(bad).unwrap_err().kind, Kind::StaticError);
    assert_eq!(prepare(bad).unwrap_err().kind, Kind::StaticError);
}
