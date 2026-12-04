//! Linked and checked program representation shared by the interpreter and emitter.
use std::collections::BTreeMap;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ty {
    Word, Bool, Symbol, Datum, Variant(usize),
}

#[derive(Debug, Clone)]
pub enum Expr {
    Word(u32), Bool(bool), Sym(String), Var(usize), Call(usize, Vec<Expr>),
    If(Box<Expr>, Box<Expr>, Box<Expr>), SymEq(Box<Expr>, Box<Expr>),
    Make(usize, usize, Option<Box<Expr>>),
    Case(Box<Expr>, Vec<Expr>), DatumCase(Box<Expr>, Vec<Expr>),
}

#[derive(Debug)]
pub struct Variant {
    pub name: String,
    pub ctors: Vec<(String, Option<Ty>)>,
}

#[derive(Debug)]
pub struct Func {
    pub unit: String,
    pub name: String,
    pub params: Vec<(String, Ty)>,
    pub ret: Ty,
    pub body: Expr,
}

#[derive(Debug)]
pub struct Program {
    pub variants: Vec<Variant>,
    pub funcs: Vec<Func>,
    pub public: BTreeMap<(String, String), usize>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Datum {
    Nil, Bool(bool), Num(u32), Sym(String), Cons(Box<Datum>, Box<Datum>),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Word(u32), Bool(bool), Symbol(String), Datum(Datum),
    Variant(usize, usize, Option<Box<Value>>),
}

pub fn valid_symbol(s: &str) -> bool {
    matches!(s, "bool->datum" | "u32->datum" | "symbol->datum") ||
        (s.as_bytes().first().map_or(false, |c| c.is_ascii_alphabetic() || *c == b'_') &&
         s.bytes().all(|c| c.is_ascii_alphanumeric() || c == b'_' || c == b'-'))
}

fn valid_datum(datum: &Datum) -> bool {
    let mut pending = vec![datum];
    while let Some(d) = pending.pop() {
        match d {
            Datum::Sym(s) if !valid_symbol(s) => return false,
            Datum::Cons(a, b) => { pending.push(a); pending.push(b); }
            _ => {}
        }
    }
    true
}

fn valid_value(p: &Program, v: &Value, ty: &Ty) -> bool {
    match (v, ty) {
        (Value::Word(_), Ty::Word) | (Value::Bool(_), Ty::Bool) => true,
        (Value::Symbol(s), Ty::Symbol) => valid_symbol(s),
        (Value::Datum(d), Ty::Datum) => valid_datum(d),
        (Value::Variant(t, k, field), Ty::Variant(expected)) if t == expected => {
            match p.variants.get(*t).and_then(|v| v.ctors.get(*k)) {
                Some((_, None)) => field.is_none(),
                Some((_, Some(ty))) => field.as_ref().map_or(false, |v| valid_value(p, v, ty)),
                None => false,
            }
        }
        _ => false,
    }
}

pub fn validate_call(p: &Program, f: usize, args: &[Value]) -> Result<(), String> {
    let fun = p.funcs.get(f).ok_or("InterfaceError: unknown function")?;
    if p.public.get(&(fun.unit.clone(), fun.name.clone())) != Some(&f) {
        return Err("InterfaceError: function is private".into());
    }
    if args.len() != fun.params.len() {
        return Err("InterfaceError: wrong number of arguments".into());
    }
    for (arg, (name, ty)) in args.iter().zip(&fun.params) {
        if !valid_value(p, arg, ty) {
            return Err(format!("InterfaceError: invalid value for argument {}", name));
        }
    }
    Ok(())
}

fn boolean(b: bool) -> &'static str { if b { "#t" } else { "#f" } }

fn encode_datum(d: &Datum) -> String {
    match d {
        Datum::Nil => "(nil)".into(),
        Datum::Bool(b) => format!("(bool {})", boolean(*b)),
        Datum::Num(n) => format!("(num {})", n),
        Datum::Sym(s) => format!("(sym {})", s),
        Datum::Cons(a, b) => format!("(cons {} {})", encode_datum(a), encode_datum(b)),
    }
}

pub fn encode(p: &Program, value: &Value) -> String {
    match value {
        Value::Word(n) => n.to_string(),
        Value::Bool(b) => boolean(*b).into(),
        Value::Symbol(s) => s.clone(),
        Value::Datum(d) => encode_datum(d),
        Value::Variant(t, k, payload) => {
            let tag = &p.variants[*t].ctors[*k].0;
            match payload {
                Some(v) => format!("({} {})", tag, encode(p, v)),
                None => format!("({})", tag),
            }
        }
    }
}
