//! Compare the checked source with the host contract on arbitrary datum shapes.
//! An invalid table row is still a valid host datum. Invalid symbol spellings
//! anywhere in that tree, however, must fail interface validation before dispatch.
use crate::{emit, eval, front, model};
use model::{Datum, Program, Value};
use std::{env, fmt::Write, fs, process::Command, time::SystemTime};

const CLIENT: &str = include_str!("../examples/app.risp");
const CATALOG: &str = include_str!("../examples/catalog.risp");

fn cons(head: Datum, tail: Datum) -> Datum {
    Datum::Cons(Box::new(head), Box::new(tail))
}

fn row(key: &str, word: u32) -> Datum {
    cons(Datum::Sym(key.to_owned()), Datum::Num(word))
}

fn expected(key: &str, mut table: &Datum) -> Option<u32> {
    while let Datum::Cons(candidate, tail) = table {
        if let Datum::Cons(label, payload) = candidate.as_ref() {
            if let (Datum::Sym(symbol), Datum::Num(n)) = (label.as_ref(), payload.as_ref()) {
                if symbol == key {
                    return Some(*n);
                }
            }
        }
        table = tail;
    }
    None
}

fn entry(program: &Program, unit: &str, name: &str) -> usize {
    program.public[&(unit.to_owned(), name.to_owned())]
}

// Independent of the checked Risp expressions. The finite cross product covers
// each outer/row/label/payload tag and alternates a recoverable suffix and a miss.
fn observations() -> Vec<(String, Datum)> {
    let key = "pear";
    let samples = [
        Datum::Nil,
        Datum::Bool(false),
        Datum::Bool(true),
        Datum::Num(0),
        Datum::Num(u32::MAX),
        Datum::Sym(key.into()),
        Datum::Sym("Pear".into()),
        cons(Datum::Bool(true), Datum::Sym("tail".into())),
    ];
    let mut inputs = Vec::new();
    for (i, left) in samples.iter().enumerate() {
        inputs.push((key.into(), left.clone()));
        inputs.push((
            key.into(),
            cons(left.clone(), cons(row(key, 17), Datum::Nil)),
        ));
        for (j, right) in samples.iter().enumerate() {
            let tail = if (i + j) % 2 == 0 {
                cons(row(key, 17), Datum::Nil)
            } else {
                Datum::Sym("tail".into())
            };
            inputs.push((key.into(), cons(cons(left.clone(), right.clone()), tail)));
        }
    }
    for symbol in ["bool->datum", "u32->datum", "symbol->datum", "Key-0"] {
        inputs.push((
            symbol.into(),
            cons(
                row(symbol, 0),
                cons(row(symbol, u32::MAX), Datum::Bool(false)),
            ),
        ));
    }
    inputs
}

#[test]
fn interpreter_and_native_cover_datum_shapes_and_both_file_orders() {
    let inputs = observations();
    let nonce = SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let dir = env::temp_dir().join(format!("risp-lookup-datums-{}-{nonce}", std::process::id()));
    fs::create_dir(&dir).unwrap();
    let mut declarations = String::from("#![forbid(unsafe_code)]\n");
    let mut calls = String::new();
    let mut answers = Vec::new();
    let mut counter = 0;
    for (order, sources) in [[CLIENT, CATALOG], [CATALOG, CLIENT]].iter().enumerate() {
        let program =
            front::prepare(&sources.iter().map(|s| s.to_string()).collect::<Vec<_>>()).unwrap();
        for (i, (key, table)) in inputs.iter().enumerate() {
            let found = expected(key, table);
            let tag = found.map_or_else(|| "(missing)".into(), |n| format!("(found {n})"));
            let fallback = 1234;
            for (unit, name, answer) in [
                ("app", "lookup", tag.clone()),
                ("catalog", "search", tag),
                ("app", "or-default", found.unwrap_or(fallback).to_string()),
            ] {
                let f = entry(&program, unit, name);
                let mut args = vec![Value::Symbol(key.clone()), Value::Datum(table.clone())];
                if name == "or-default" {
                    args.push(Value::Word(fallback));
                }
                let actual = eval::invoke(&program, f, args.clone()).unwrap();
                assert_eq!(
                    model::encode(&program, &actual),
                    answer,
                    "{unit}.{name} on {table:?}"
                );
                // Exercise both link orders, and compile each call exactly once.
                if i % 2 != order {
                    continue;
                }
                let mut native = emit::emit_call(&program, f, &args).unwrap();
                native.push_str("\npub(super) fn observe() { main() }\n");
                fs::write(dir.join(format!("call{counter}.rs")), native).unwrap();
                writeln!(declarations, "mod call{counter};").unwrap();
                writeln!(calls, "    call{counter}::observe();").unwrap();
                answers.push(answer);
                counter += 1;
            }
        }
    }
    let src = dir.join("batch.rs");
    fs::write(&src, format!("{declarations}\nfn main() {{\n{calls}}}\n")).unwrap();
    let binary = dir.join(format!("batch{}", env::consts::EXE_SUFFIX));
    let out = Command::new(env::var_os("RUSTC").unwrap_or_else(|| "rustc".into()))
        .arg("--edition=2021")
        .arg(&src)
        .arg("-o")
        .arg(&binary)
        .output()
        .unwrap();
    assert!(
        out.status.success(),
        "{}\n{}",
        dir.display(),
        String::from_utf8_lossy(&out.stderr)
    );
    let out = Command::new(&binary).output().unwrap();
    assert!(
        out.status.success(),
        "{}\n{}",
        dir.display(),
        String::from_utf8_lossy(&out.stderr)
    );
    let actual = String::from_utf8(out.stdout).unwrap();
    assert_eq!(actual.lines().collect::<Vec<_>>(), answers);
    assert_eq!(counter, inputs.len() * 3);
    fs::remove_dir_all(dir).unwrap();
}

#[test]
fn invalid_requests_fail_in_both_rust_backends_before_lookup() {
    let program = front::prepare(&[CLIENT.to_owned(), CATALOG.to_owned()]).unwrap();
    let lookup = entry(&program, "app", "lookup");
    let hidden = program
        .funcs
        .iter()
        .position(|f| f.unit == "catalog" && f.name == "walk")
        .unwrap();
    let key = Value::Symbol("pear".into());
    let bad_tail = cons(row("pear", 0), cons(row("bad!", 3), Datum::Nil));
    for (target, args) in [
        (
            lookup,
            vec![Value::Symbol("bad?".into()), Value::Datum(Datum::Nil)],
        ),
        (lookup, vec![key.clone(), Value::Datum(bad_tail)]),
        (lookup, vec![key.clone(), Value::Word(1)]),
        (lookup, vec![key.clone()]),
        (hidden, vec![key.clone(), Value::Datum(Datum::Nil)]),
        (usize::MAX, vec![key, Value::Datum(Datum::Nil)]),
    ] {
        assert!(eval::invoke(&program, target, args.clone())
            .unwrap_err()
            .starts_with("InterfaceError"));
        assert!(emit::emit_call(&program, target, &args)
            .unwrap_err()
            .starts_with("InterfaceError"));
    }
}
