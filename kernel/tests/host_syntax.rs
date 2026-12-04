use risp_kernel::{prepare, read, string_literal, Kind, Node, Type};

#[test]
fn string_lexing_and_offsets() {
    let raw = "\0\u{7f}\u{85}\n\t\r\\\";()🦀世界";
    let spelling = string_literal(raw);
    let src = format!("({spelling} next)");
    let form = read(&src).unwrap().pop().unwrap();
    let items = form.list().unwrap();
    assert_eq!(items[0].node, Node::String(raw.to_owned()));
    assert_eq!(items[0].start, 1);
    assert_eq!(items[0].end, spelling.len() + 1);
    assert_eq!(items[1].start, spelling.len() + 2);
    assert_eq!(items[1].atom().unwrap(), "next");
    for text in [
        r#""\q""#,
        r#""\u{}""#,
        r#""\u{110000}""#,
        r#""\u{d800}""#,
        r#""\u{0000000}""#,
        "\"bad\n\"",
        "\"unfinished",
        "world!",
        "世",
        "; 非ASCII",
    ] {
        assert_eq!(read(text).unwrap_err().kind, Kind::ReadError, "{text:?}");
    }
}

#[test]
fn host_primitive_signatures_and_affine_text() {
    let ready = prepare(
        r#"
        (def message () () String "Hello, world!")
        (def greet () ((text String)) Unit (print text))
        (def copy-text-file () ((in-path String) (out-path String)) Unit
          (write-file out-path (read-file in-path)))
        (def stream () () Bool
          (begin (eprint "ready") (print (read-line)) (signal-pending)))
    "#,
    )
    .unwrap();
    assert!(!Type::String.copyable(&[]));
    assert!(Type::String.portable());
    assert!(!ready.may_perform_io("message"));
    assert!(ready.may_perform_io("copy-text-file"));
    assert_eq!(
        ready.try_typing_certificate().unwrap_err().kind,
        Kind::InterfaceError
    );
    for (src, kind) in [
        ("(def f () () Unit (print 0))", Kind::StaticError),
        (
            r#"(def f () () String (read-file "a" "b"))"#,
            Kind::FrontError,
        ),
        (
            "(def f () ((s String)) Unit (begin (print s) (print s)))",
            Kind::StaticError,
        ),
        (
            r#"(def f () () Datum (quote (x "text")))"#,
            Kind::FrontError,
        ),
    ] {
        assert_eq!(prepare(src).unwrap_err().kind, kind, "{src}");
    }
}

#[test]
fn replay_effects_follow_recursive_direct_and_indirect_calls() {
    let ready = prepare(
        r#"
        (def clean () ((n U32)) U32 n)
        (def echo () ((n U32)) U32 (begin (print "x") n))
        (def a () ((n U32)) U32 (if (is-zero n) (b n) n))
        (def b () ((n U32)) U32 (if (is-zero n) (a n) (echo n)))
        (def dispatch-word () ((n U32)) U32 (invoke (fn-val a) n))
        (def outer () ((n U32)) U32 (dispatch-word n))
    "#,
    )
    .unwrap();
    assert!(!ready.may_perform_io("clean"));
    for name in ["echo", "a", "b", "dispatch-word", "outer"] {
        assert!(ready.may_perform_io(name), "{name}");
    }
    let pure = prepare("(def f () ((n U32)) U32 n) (def g () ((n U32)) U32 (invoke (fn-val f) n))")
        .unwrap();
    assert!(!pure.may_perform_io("g"));
    assert!(!pure.uses_host_extension());
    assert!(pure.try_typing_certificate().is_ok());
}

#[test]
fn proof_replay_cannot_receive_or_invoke_a_host_callback() {
    use risp_kernel::Value;
    let m = prepare(
        r#"
        (def echo () ((n U32)) U32 (begin (print "x") n))
        (def run-callback () ((k (Fn (U32) U32))) U32 (invoke k 1))
        (def indirect () ((n U32)) U32 (run-callback (fn-val echo)))
        (def unused () ((n U32)) U32 (if #t n (indirect n)))
    "#,
    )
    .unwrap();
    assert_eq!(
        m.invoke("run-callback", &[], vec![Value::Function("echo".into())])
            .unwrap_err()
            .kind,
        Kind::InterfaceError
    );
    for name in ["echo", "indirect", "unused"] {
        assert_eq!(
            m.replay_word(name, 42, 1024).unwrap_err().kind,
            Kind::StaticError
        );
    }
    for name in ["String", "print", "read-file", "signal-pending"] {
        let src = format!("(def {name} () () U32 0)");
        assert_eq!(prepare(&src).unwrap_err().kind, Kind::FrontError);
    }
    assert!(prepare("(def f () () Symbol (symbol print))")
        .unwrap()
        .try_typing_certificate()
        .is_ok());
    let bad_view = r#"(view v (a) ((r (ref a U32))) (ref a U32)
                        (let x String (read-line) (project r)))"#;
    assert_eq!(prepare(bad_view).unwrap_err().kind, Kind::FrontError);
}

#[test]
fn effect_rows_follow_mutually_recursive_and_indirect_calls() {
    use risp_kernel::HostEffect::*;
    use std::collections::BTreeSet;

    let m = prepare(
        r#"
        (def a () ((again Bool)) Unit (if again (b #f) (print (read-line))))
        (def b () ((again Bool)) Unit (if again (a #f) (eprint "done")))
        (def poll () ((again Bool)) Unit (if (signal-pending) (b again) (unit)))
        (def indirect () ((again Bool)) Unit
          (invoke (if again (fn-val a) (fn-val poll)) again))
        (def choose () () Unit (if #f (indirect #t) (unit)))
        (def pure-one () () Unit (unit))
        "#,
    )
    .unwrap();
    assert_eq!(
        m.host_effects("a").unwrap(),
        &BTreeSet::from([Print, Eprint, ReadLine])
    );
    for name in ["indirect", "choose"] {
        assert_eq!(
            m.host_effects(name).unwrap(),
            &BTreeSet::from([Print, Eprint, ReadLine, SignalPending])
        );
    }
    assert!(m.host_effects("pure-one").unwrap().is_empty());
    assert!(m.host_effects("missing").is_none());
}

#[test]
fn precise_callback_rows_preserve_replay_and_wrapper_decisions() {
    let m = prepare(
        r#"
        (def write () ((s String)) Unit (write-file "audit" s))
        (def print-line () ((s String)) Unit (print s))
        (def inner () ((s String)) Unit (invoke (fn-val print-line) s))
        (def outer () ((s String)) Unit (invoke (fn-val inner) s))
        (def send () ((cb (Fn (String) Unit))) Unit (invoke cb (read-line)))
        (def terminal () () Unit (send (fn-val outer)))
        (def indirect-terminal () () Unit (invoke (fn-val send) (fn-val outer)))
        (def lambda-terminal () () Unit
          (invoke (lambda ((cb (Fn (String) Unit))) Unit (send cb)) (fn-val outer)))
        (def select () ((cb (Fn (String) Unit))) (Fn (String) Unit) cb)
        (def selected-file () () Unit (send (invoke (fn-val select) (fn-val write))))
        (def log-file () () Unit (send (fn-val write)))
        (def identity () ((x U32)) U32 x)
        (def quiet-word () ((x U32)) U32 (invoke (fn-val identity) x))
        (def quiet-unit () () Unit (begin (drop (quiet-word 0)) (unit)))
    "#,
    )
    .unwrap();
    assert!(m.may_perform_io("quiet-word"));
    let row = |name| m.effect_scheme(name).unwrap().to_string();
    assert_eq!(row("send"), "(read-line (row 0))");
    assert_eq!(row("terminal"), "(print read-line)");
    assert_eq!(row("indirect-terminal"), row("terminal"));
    assert_eq!(row("lambda-terminal"), row("terminal"));
    assert_eq!(row("selected-file"), row("log-file"));
    assert_eq!(row("log-file"), "(read-line write-file)");
    assert_eq!(row("quiet-word"), "()");
    assert_eq!(row("quiet-unit"), "()");
    assert!(m.suppresses_unit_return("quiet-unit", &[]));
    assert_eq!(
        m.replay_word("quiet-word", 3, 100).unwrap_err().kind,
        Kind::StaticError
    );
}

#[test]
fn mutated_function_result_retains_its_possible_effects() {
    let m = prepare(
        r#"
        (def quiet () () Unit (unit))
        (def save () () Unit (write-file "out" "text"))
        (def choose () () (Fn () Unit)
          (begin (let-mut out (Fn () Unit) (fn-val quiet))
                 (assign-root out (fn-val save)) out))
        (def run () () Unit (invoke (choose)))
    "#,
    )
    .unwrap();
    assert_eq!(m.effect_scheme("choose").unwrap().to_string(), "()");
    assert!(m
        .effect_scheme("run")
        .unwrap()
        .operations
        .contains(&risp_kernel::HostEffect::WriteFile));
}

#[test]
fn factory_effects_follow_each_invocation_and_its_returned_callback() {
    let m = prepare(
        r#"
        (def write () ((s String)) Unit (write-file "saved" s))
        (def make () () (Fn (String) Unit) (begin (eprint "created") (fn-val write)))
        (def make-maker () () (Fn () (Fn (String) Unit))
          (begin (print "outer") (fn-val make)))
        (def obtain () ((f (Fn () (Fn (String) Unit)))) (Fn (String) Unit) (invoke f))
        (def obtain-twice () ((f (Fn () (Fn () (Fn (String) Unit))))) (Fn (String) Unit)
          (obtain (invoke f)))
        (def get () () (Fn (String) Unit) (obtain-twice (fn-val make-maker)))
        (def use () () Unit (invoke (get) (read-line)))
        (def pair-factory () () (Pair Bool (Fn () (Fn (String) Unit)))
          (pair #f (fn-val make)))
        "#,
    )
    .unwrap();
    let row = |name, stage| m.effect_scheme_at(name, stage).unwrap().to_string();
    assert_eq!(row("obtain", 0), "((row 0))");
    assert_eq!(row("obtain", 1), "((row 0 1))");
    assert_eq!(row("obtain-twice", 0), "((row 0) (row 0 1))");
    assert_eq!(row("obtain-twice", 1), "((row 0 2))");
    assert_eq!(row("get", 0), "(print eprint)");
    assert_eq!(row("get", 1), "(write-file)");
    assert_eq!(row("use", 0), "(print eprint read-line write-file)");
    assert_eq!(row("pair-factory", 0), "()");
    assert_eq!(row("pair-factory", 1), "(eprint)");
    assert_eq!(row("pair-factory", 2), "(write-file)");
    assert!(m.effect_scheme_at("get", 2).is_none());
    assert!(m.effect_scheme_at("use", 1).is_none());
    assert!(m.effect_scheme_at("missing", 0).is_none());
}

#[test]
fn local_factory_item_has_enough_stages_without_a_factory_parameter() {
    let m = prepare(
        r#"
        (def write () () Unit (write-file "saved" "value"))
        (def make () () (Fn () Unit) (begin (eprint "created") (fn-val write)))
        (def local () () Unit (begin (let f (Fn () (Fn () Unit)) (fn-val make))
                                      (invoke (invoke f))))
        "#,
    )
    .unwrap();
    assert_eq!(
        m.effect_scheme("local").unwrap().to_string(),
        "(eprint write-file)"
    );
}

#[test]
fn capturing_factory_rows_specialize_saved_callbacks_and_paths() {
    let m = prepare(
        r#"
        (def writer () ((path String)) (Fn (String) Unit)
          (begin (eprint "open") (lambda ((s String)) Unit (write-file path s))))
        (def later () ((cb (Fn (String) Unit)) (s String)) (Fn () Unit)
          (lambda () Unit (invoke cb s)))
        (def two () () Unit
          (begin (let log (Fn (String) Unit) (writer "a"))
                 (let action (Fn () Unit) (later log "message"))
                 (drop (invoke action))
                 (invoke action)))
        (def nested () ((path String)) (Fn () (Fn (String) Unit))
          (lambda () (Fn (String) Unit) (lambda ((s String)) Unit (write-file path s))))
        "#,
    )
    .unwrap();
    let row = |f, k| m.effect_scheme_at(f, k).unwrap().to_string();
    assert_eq!(row("writer", 0), "(eprint)");
    assert_eq!(row("writer", 1), "(write-file)");
    assert_eq!(row("later", 0), "()");
    assert_eq!(row("later", 1), "((row 0))");
    assert_eq!(row("two", 0), "(eprint write-file)");
    assert_eq!(row("nested", 0), "()");
    assert_eq!(row("nested", 1), "()");
    assert_eq!(row("nested", 2), "(write-file)");
}

#[test]
fn closure_creation_moves_only_free_owners_and_respects_shadowing() {
    use risp_kernel::Value;
    let used_after_capture =
        "(def bad () ((s String)) String (begin (drop (lambda () String s)) s))";
    assert_eq!(
        prepare(used_after_capture).unwrap_err().kind,
        Kind::StaticError
    );
    let shared_capture = "(def bad () ((shared s U32)) (Fn () U32) (lambda () U32 (load s)))";
    assert_eq!(prepare(shared_capture).unwrap_err().kind, Kind::FrontError);
    let m = prepare(
        r#"
      (def use () ((path String)) (Pair String String)
        (begin (let f (Fn () String) (lambda () String (begin (let path String "inner") path)))
               (pair path (invoke f))))
      (def returned () ((s String)) (Fn () String) (lambda () String s))
      (def both () () (Pair String String)
        (begin (let a (Fn () String) (returned "first"))
               (let b (Fn () String) (returned "second"))
               (drop (invoke b)) (drop (invoke a))
               (pair (invoke b) (invoke a))))
      "#,
    )
    .unwrap();
    let text = |s: &str| Value::String(s.to_owned());
    let pair = |a, b| Value::Pair(Box::new(text(a)), Box::new(text(b)));
    assert_eq!(
        m.invoke("use", &[], vec![text("outer")]).unwrap(),
        pair("outer", "inner")
    );
    assert_eq!(
        m.invoke("both", &[], vec![]).unwrap(),
        pair("second", "first")
    );
}
