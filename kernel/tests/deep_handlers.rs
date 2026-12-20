use risp_kernel::{prepare, Value};

#[test]
fn branch_local_resumes_and_user_binders_are_hygienic() {
    let p = prepare(
        r#"
        (effect Step (go (Bool) Unit))
        (def run () ((b Bool)) U32
          (handle (begin (perform Step.go b) 7)
            (Step.go (x k)
              (begin (let __risp_answer_1 10)
                (if x
                  (add __risp_answer_1 (resume k (unit)))
                  (begin (let value U32 (resume k (unit))) (add value 20)))))))"#,
    )
    .unwrap();
    for (arg, n) in [(true, 17), (false, 27)] {
        assert_eq!(
            p.invoke("run", &[], vec![Value::Bool(arg)]).unwrap(),
            Value::U32(n)
        );
    }
}

#[test]
fn callback_answers_are_transformed_at_the_delimiter() {
    let p = prepare(
        r#"
        (effect E (ask () String))
        (def decorate () ((f (Fn (String) String))) (Fn (String) String)
          (lambda ((s String)) String (string-concat "[" (string-concat (invoke f s) "]"))))
        (def run () () String
          (invoke
            (handle (begin (let a (perform E.ask)) (lambda ((b String)) String (string-concat a b)))
              (E.ask (k) (decorate (resume k "yes"))))
            "!"))"#,
    )
    .unwrap();
    assert_eq!(
        p.invoke("run", &[], vec![]).unwrap(),
        Value::String("[yes!]".into())
    );
}

#[test]
fn no_implicit_duplication_or_escape_through_non_tail_contexts() {
    for body in [
        "(add (resume k 1) (resume k 2))",
        "(add (resume k (resume k 1)) 2)",
        "(if #t (add 1 (resume k 1)) 0)",
        "(begin (drop (resume k 1)) (resume k 2))",
        "(begin (let answer (resume k 1)) (invoke (lambda () U32 (resume k answer))))",
        "(begin (let-mut value 5) (add (resume k 1) value))",
        "(begin (let answer (resume k 1)) (unit))",
        "(add (resume k (unit)) 1)",
        "(begin (for-each i (list U32 1) (drop (resume k i))) 1)",
    ] {
        let src = format!(
            "(effect E (op () U32)) (def test () () U32 (handle (perform E.op) (E.op (k) {body})))"
        );
        assert!(prepare(&src).is_err(), "accepted {body}");
    }
    for src in [
        "(effect E (op ((Fn ((Cont U32 U32)) U32)) Unit))",
        "(effect E (op () (List (Fn ((Cont U32 U32)) U32))))",
        "(def bad () ((k (Cont U32 U32))) U32 (add (resume k 1) 1))",
        "(def bad () () U32 (@after 0 (lambda ((v U32)) U32 v)))",
    ] {
        assert!(prepare(src).is_err(), "accepted {src}");
    }
}
