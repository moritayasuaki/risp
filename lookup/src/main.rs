#![forbid(unsafe_code)]
mod emit;
mod eval;
mod front;
mod model;
#[cfg(test)]
mod host_tests;

use model::{Datum, Value};
use std::{env, fs, path::PathBuf, process};

const USAGE: &str = "Usage: risp-typed-lookup [--modules DIR] check\n       risp-typed-lookup [--modules DIR] (eval|emit) KEY [NAME=WORD ...] [--fallback WORD]";

fn word(text: &str) -> Result<u32, String> {
    if text.is_empty() || !text.bytes().all(|b| b.is_ascii_digit()) {
        return Err("InterfaceError: expected an unsigned decimal word".into());
    }
    text.parse().map_err(|_| "InterfaceError: expected a word in 0..4294967295".into())
}

fn run() -> Result<(), String> {
    let mut input = env::args().skip(1).peekable();
    let dir = if input.peek().map(String::as_str) == Some("--modules") {
        input.next();
        PathBuf::from(input.next().ok_or(USAGE)?)
    } else { PathBuf::from("examples") };
    let action = input.next().ok_or(USAGE)?;
    if action == "--help" || action == "-h" { println!("{}", USAGE); return Ok(()); }
    if !matches!(action.as_str(), "check" | "eval" | "emit") { return Err(USAGE.into()); }
    let mut paths = Vec::new();
    for path in fs::read_dir(&dir).map_err(|e| format!("{}: {}", dir.display(), e))? {
        let p = path.map_err(|e| e.to_string())?.path();
        if p.extension().and_then(|s| s.to_str()) == Some("risp") { paths.push(p); }
    }
    paths.sort();
    if paths.is_empty() { return Err("FrontError: no .risp compilation units".into()); }
    let mut sources = Vec::new();
    for path in paths {
        let bytes = fs::read(&path).map_err(|e| format!("{}: {}", path.display(), e))?;
        let source = String::from_utf8(bytes).map_err(|_| format!("ReadError: non-ASCII source in {}", path.display()))?;
        sources.push(source);
    }
    let program = front::prepare(&sources)?;
    if action == "check" {
        if input.next().is_some() { return Err(USAGE.into()); }
        for (module, name) in program.public.keys() { println!("{} {}", module, name); }
        return Ok(());
    }

    let key = input.next().ok_or(USAGE)?;
    let mut rows = Vec::new();
    let mut fallback = None;
    while let Some(arg) = input.next() {
        if arg == "--fallback" {
            if fallback.is_some() { return Err(USAGE.into()); }
            fallback = Some(word(&input.next().ok_or(USAGE)?)?);
        } else {
            let (name, amount) = arg.split_once('=').ok_or(USAGE)?;
            rows.push(Datum::Cons(Box::new(Datum::Sym(name.into())), Box::new(Datum::Num(word(amount)?))));
        }
    }
    let table = rows.into_iter().rev().fold(Datum::Nil, |tail, head|
        Datum::Cons(Box::new(head), Box::new(tail)));
    let mut args = vec![Value::Symbol(key), Value::Datum(table)];
    let name = match fallback {
        None => "lookup",
        Some(n) => { args.push(Value::Word(n)); "or-default" }
    };
    let id = program.public.get(&(String::from("app"), String::from(name)))
        .ok_or_else(|| format!("InterfaceError: app.{} is unavailable", name))?;
    if action == "emit" {
        print!("{}", emit::emit_call(&program, *id, &args)?);
    } else {
        println!("{}", model::encode(&program, &eval::invoke(&program, *id, args)?));
    }
    Ok(())
}

fn main() {
    if let Err(msg) = run() {
        eprintln!("{}", msg);
        process::exit(1);
    }
}
