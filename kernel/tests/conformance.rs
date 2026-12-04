use risp_kernel::*;
const SPEC: &str = include_str!("../../spec/risp-kernel-spec.md");
const INTERP: &str = include_str!("../../spec/risp-interpreter-spec.md");
const FUEL: &str = include_str!("../../risp-replay-fuel.md");
fn listings(text: &str) -> impl Iterator<Item = &str> {
    text.split("```lisp\n")
        .skip(1)
        .map(|s| s.split_once("\n```").unwrap().0)
}
fn cons(a: Datum, b: Datum) -> Datum {
    Datum::Cons(Box::new(a), Box::new(b))
}
fn pair(a: Value, b: Value) -> Value {
    Value::Pair(Box::new(a), Box::new(b))
}
#[test]
fn published_ordinary_modules() {
    let section = SPEC
        .split_once("### 10. Core")
        .unwrap()
        .1
        .split_once("### 11.")
        .unwrap()
        .0;
    let mut counts = [0; 2];
    for text in listings(section) {
        let line = text.lines().next().unwrap();
        if line.starts_with(";; reject") {
            assert_eq!(prepare(text).unwrap_err().kind, Kind::StaticError, "{line}");
            counts[1] += 1;
        } else {
            assert!(line.starts_with(";; accept"));
            let expected = line.split_whitespace().last().unwrap();
            let expected = match expected {
                "#t" => Value::Bool(true),
                n => Value::U32(n.parse().unwrap()),
            };
            assert_eq!(
                prepare(text).unwrap().invoke("run", &[], vec![]).unwrap(),
                expected,
                "{line}"
            );
            counts[0] += 1;
        }
    }
    assert_eq!(counts, [8, 11]);
}
#[test]
fn ownership_orderings() {
    let good = include_str!("../../ownership/last-use.risp");
    let bad = include_str!("../../ownership/write-before-read.risp");
    assert_eq!(
        prepare(good)
            .unwrap()
            .invoke("last-use", &[], vec![])
            .unwrap(),
        Value::U32(3)
    );
    assert_eq!(prepare(bad).unwrap_err().kind, Kind::StaticError);
}
#[test]
fn list_module_and_call_pins() {
    let core = listings(INTERP)
        .find(|s| s.starts_with("(def is-cons "))
        .unwrap();
    let mut more = listings(INTERP).skip_while(|s| !s.starts_with("(def both-cons"));
    let both = more.next().unwrap();
    let before = more.next().unwrap();
    let child = more.next().unwrap();
    let program = prepare(&format!("{core}\n{both}")).unwrap();
    let atoms = vec![
        Datum::Nil,
        Datum::Num(7),
        Datum::Bool(false),
        Datum::Sym("x".into()),
    ];
    let mut trees = atoms.clone();
    for _ in 0..2 {
        let prev = trees;
        trees = atoms.clone();
        for l in &prev {
            for r in &prev {
                trees.push(cons(l.clone(), r.clone()))
            }
        }
    }
    assert_eq!(trees.len(), 404);
    for tree in trees {
        let is_cons = matches!(tree, Datum::Cons(..));
        let mut count = 0;
        let mut tail = &tree;
        while let Datum::Cons(_, t) = tail {
            count += 1;
            tail = t
        }
        let x = Value::Datum(tree);
        for (name, want) in [
            ("exchange-live", Value::Datum(Datum::Nil)),
            ("same-list", Value::Bool(is_cons)),
            (
                "inspect-and-keep",
                pair(Value::Bool(is_cons), pair(Value::U32(count), x.clone())),
            ),
        ] {
            assert_eq!(
                program.invoke(name, &[], vec![x.clone()]).unwrap(),
                want,
                "{name}"
            );
        }
    }
    for bad in [before, child] {
        assert_eq!(
            prepare(&format!("{core}\n{bad}")).unwrap_err().kind,
            Kind::StaticError
        );
    }
    let good = child.replace("(spine (reborrow t))", "0");
    let d = Value::Datum(cons(Datum::Num(0), Datum::Nil));
    assert_eq!(
        prepare(&format!("{core}\n{good}"))
            .unwrap()
            .invoke("bad-child", &[], vec![d])
            .unwrap(),
        Value::U32(0)
    );
    assert_eq!(
        program
            .invoke("singleton-symbol", &[], vec![Value::Symbol("today".into())])
            .unwrap(),
        Value::Datum(cons(Datum::Sym("today".into()), Datum::Nil))
    );
    assert_eq!(
        program
            .invoke("scalar-pair", &[], vec![Value::Bool(false), Value::U32(7)])
            .unwrap(),
        Value::Datum(cons(Datum::Bool(false), Datum::Num(7)))
    );
}
fn boundary(ready: &Ready, name: &str, input: u32, expected: u32, k: u32) {
    assert_eq!(
        ready.replay_word(name, input, k - 1).unwrap_err().kind,
        Kind::StaticError,
        "{name}"
    );
    for sufficient in [k, k + 1] {
        assert_eq!(
            ready.replay_word(name, input, sufficient).unwrap(),
            expected,
            "{name}"
        )
    }
}
#[test]
fn replay_witnesses() {
    let base = prepare(listings(FUEL).next().unwrap()).unwrap();
    for (name, input, answer, k) in [
        ("id", 7, 7, 2),
        ("inc", 7, 8, 3),
        ("nested", 7, 9, 5),
        ("indirect", 7, 8, 4),
        ("flat", 7, 7, 4),
        ("choose", 0, 7, 4),
        ("choose", 1, 12, 5),
        ("discard", 7, 7, 4),
        ("tagged", 7, 7, 4),
        ("borrowed", 7, 7, 5),
        ("via-word", 7, 7, 6),
    ] {
        boundary(&base, name, input, answer, k)
    }
    let extra = prepare(include_str!("../../fuel/extra.risp")).unwrap();
    for line in include_str!("../../fuel/extra.json")
        .lines()
        .filter(|s| s.contains('"'))
    {
        let fields: Vec<_> = line
            .trim()
            .trim_end_matches(',')
            .trim_matches(&['[', ']'][..])
            .split(',')
            .map(str::trim)
            .collect();
        let num = |i: usize| fields[i].parse().unwrap();
        boundary(&extra, fields[0].trim_matches('"'), num(1), num(2), num(3))
    }
}
#[test]
fn host_validation_and_runtime_limits() {
    let prog=prepare("(def read-copy ((T Copy)) ((shared r T)) T (load r)) (def loop-word () ((n U32)) U32 (loop-word n)) (def sink () ((x Datum)) Unit (unit))").unwrap();
    assert_eq!(
        prog.invoke("read-copy", &[Type::U32], vec![Value::U32(17)])
            .unwrap(),
        Value::U32(17)
    );
    for result in [
        prog.invoke("read-copy", &[Type::Datum], vec![Value::Datum(Datum::Nil)]),
        prog.invoke_bounded(
            "sink",
            &[],
            vec![Value::Datum(cons(Datum::Nil, Datum::Sym("no!".into())))],
            0,
        ),
        prog.invoke("hidden", &[], vec![]),
    ] {
        assert_eq!(result.unwrap_err().kind, Kind::InterfaceError)
    }
    assert_eq!(
        prog.invoke_bounded("loop-word", &[], vec![Value::U32(0)], 100_000)
            .unwrap_err()
            .kind,
        Kind::Limit
    );
}
#[test]
fn symbols_names_and_scopes() {
    for s in [
        "(quote x!)",
        "(quote ?)",
        "'",
        ";ä",
        "4294967296",
        ")",
        "(",
        "x\u{c}",
    ] {
        assert_eq!(read(s).unwrap_err().kind, Kind::ReadError)
    }
    assert_eq!(read(";?!'\n\t\r(quote u32->datum)").unwrap().len(), 1);
    for s in [
        "(def run () () Unit (when #t (unit)))",
        "(def run () () Datum (begin (let x Datum (quote b)) (borrow r shared x) r))",
        "(def cap () ((shared x U32)) (Fn () U32) (lambda () U32 (load x)))",
        "(def cap ((T)) () U32 (invoke (lambda () T 0)))",
    ] {
        assert_eq!(prepare(s).unwrap_err().kind, Kind::FrontError, "{s}");
    }
}

#[test]
fn front_errors_take_precedence_across_the_module() {
    for source in [
        "(def a () () U32 #t) (def b () () Unit undeclared)",
        "(def a () () U32 (add #t undeclared))",
        "(def a () () U32 (a (share wrong)))",
        "(def a () () U32 #t) (def b () ((mut x String)) (Fn () String) (lambda () String x))",
        "(def a () () U32 #t) (def b () ((shared x U32)) (Fn () U32) (lambda () U32 (load x)))",
        "(def a () () U32 #t) (view bad (a) ((r (ref a U32))) (ref a U32) (let n U32 #f (project wrong)))",
        "(view bad (a) ((r (ref a U32))) (ref a Bool) (project r)) (def a () () U32)"]{
        assert_eq!(prepare(source).unwrap_err().kind,Kind::FrontError,"{source}");
    }
}

#[test]
fn replacement_remains_installed_through_every_cleanup_step() {
    let src = listings(INTERP)
        .find(|s| s.starts_with("(def is-cons "))
        .unwrap();
    let mut trace = vec![];
    let ready = prepare(src).unwrap();
    let input = Value::Datum(cons(Datum::Sym("a".into()), Datum::Nil));
    assert_eq!(
        ready
            .invoke_traced("exchange-live", &[], vec![input], 1000, &mut trace)
            .unwrap(),
        Value::Datum(Datum::Nil)
    );
    assert_eq!(
        trace.iter().map(|e| e.operation).collect::<Vec<_>>(),
        ["issue", "exchange", "cleanup", "cleanup", "cleanup", "touch", "move"]
    );
    let exchange = &trace[1];
    assert!(src[exchange.offset..].starts_with("(write-ref"));
    for e in &trace[1..] {
        assert_eq!(
            (e.root, e.activation, e.referent_tag),
            (exchange.root, exchange.activation, "nil")
        );
    }
    assert_eq!(
        trace
            .iter()
            .filter_map(|e| e.retired_tag)
            .collect::<Vec<_>>(),
        ["cons", "sym", "nil"]
    );
}
#[test]
fn tree_boundary_and_host_function_types() {
    let mut xs = read("(def datum-value () () Datum (quote valid))").unwrap();
    if let Node::List(def) = &mut xs[0].node {
        if let Node::List(q) = &mut def[5].node {
            q[1].node = Node::Atom("invalid?".into())
        }
    }
    assert_eq!(prepare_trees(&xs).unwrap_err().kind, Kind::FrontError);
    let prog = prepare("(def ptr () ((shared f (Fn () U32))) U32 1)").unwrap();
    assert_eq!(
        prog.invoke("ptr", &[], vec![Value::Function("ptr".into())])
            .unwrap_err()
            .kind,
        Kind::InterfaceError
    );
}
