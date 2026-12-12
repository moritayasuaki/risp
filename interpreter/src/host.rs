//! Text transport for the disjoint mathematical host constructors in §19.
use crate::{Datum, Error, Kind, Result, Type, Value};
use risp_kernel::{identifier, read_portable, Node, Tree};

fn invalid() -> Error {
    Error::new(Kind::InterfaceError, 0, "invalid portable call syntax")
}
fn one(s: &str) -> Result<Tree> {
    let mut trees = read_portable(s).map_err(|mut e| {
        if e.kind == Kind::Limit {
            e.message = "Limit(interface): portable value exceeds parser nesting budget".into();
        } else {
            e.kind = Kind::InterfaceError;
        }
        e
    })?;
    if trees.len() != 1 {
        return Err(invalid());
    }
    Ok(trees.pop().unwrap())
}
fn boolean(t: &Tree) -> Result<bool> {
    match t.atom()? {
        "#t" => Ok(true),
        "#f" => Ok(false),
        _ => Err(invalid()),
    }
}
fn word(t: &Tree) -> Result<u32> {
    risp_kernel::word_literal(t.atom()?).ok_or_else(invalid)
}
fn symbol(t: &Tree) -> Result<String> {
    let name = t.atom()?;
    if identifier(name) {
        Ok(name.into())
    } else {
        Err(invalid())
    }
}
fn datum(t: &Tree) -> Result<Datum> {
    if t.atom() == Ok("nil") {
        return Ok(Datum::Nil);
    }
    Ok(match t.form()? {
        ("bool", [b]) => Datum::Bool(boolean(b)?),
        ("num", [n]) => Datum::Num(word(n)?),
        ("sym", [s]) => Datum::Sym(symbol(s)?),
        ("cons", [a, b]) => Datum::Cons(Box::new(datum(a)?), Box::new(datum(b)?)),
        _ => return Err(invalid()),
    })
}
fn value(t: &Tree) -> Result<Value> {
    if t.atom() == Ok("unit") {
        return Ok(Value::Unit);
    }
    Ok(match t.form()? {
        ("word", [n]) => Value::U32(word(n)?),
        ("bytes", [v]) => {
            let Node::String(s) = &v.node else {
                return Err(invalid());
            };
            Value::Bytes(risp_kernel::binary::unhex(s).map_err(|_| invalid())?)
        }
        ("i64", [n]) => Value::I64(n.atom()?.parse().map_err(|_| invalid())?),
        ("f64", [s]) => {
            let (Node::String(text) | Node::Atom(text)) = &s.node else {
                return Err(invalid());
            };
            Value::F64(risp_kernel::numbers::Float::new(
                text.parse().map_err(|_| invalid())?,
            ))
        }
        ("date", [s]) => {
            let Node::String(s) = &s.node else {
                return Err(invalid());
            };
            Value::Date(risp_kernel::numbers::Date::parse(s).ok_or_else(invalid)?)
        }
        ("boolean", [b]) => Value::Bool(boolean(b)?),
        ("symbol", [s]) => Value::Symbol(symbol(s)?),
        (
            "string",
            [Tree {
                node: Node::String(s),
                ..
            }],
        ) => Value::String(s.clone()),
        (
            "json",
            [Tree {
                node: Node::String(s),
                ..
            }],
        ) => Value::Json(risp_kernel::formats::parse(s).map_err(|_| invalid())?),
        ("datum", [d]) => Value::Datum(datum(d)?),
        ("ok", [v]) => Value::Success(Box::new(value(v)?)),
        ("err", [v]) => {
            let Value::String(msg) = value(v)? else {
                return Err(invalid());
            };
            Value::Failure(msg)
        }
        ("list", xs) => Value::List(xs.iter().map(value).collect::<Result<_>>()?),
        ("map", xs) => {
            let mut map = std::collections::BTreeMap::new();
            for entry in xs {
                let [k, v] = entry.list()? else {
                    return Err(invalid());
                };
                let Value::String(k) = value(k)? else {
                    return Err(invalid());
                };
                if map.insert(k, value(v)?).is_some() {
                    return Err(invalid());
                }
            }
            Value::Map(map)
        }
        ("pair", [a, b]) => Value::Pair(Box::new(value(a)?), Box::new(value(b)?)),
        _ => return Err(invalid()),
    })
}
fn ground(t: &Tree) -> Result<Type> {
    Ok(match &t.node {
        Node::Atom(s) => match s.as_str() {
            "U32" => Type::U32,
            "I64" => Type::I64,
            "F64" => Type::F64,
            "Date" => Type::Date,
            "Bool" => Type::Bool,
            "Symbol" => Type::Symbol,
            "Unit" => Type::Unit,
            "Datum" => Type::Datum,
            "String" => Type::String,
            "Bytes" => Type::Bytes,
            "Json" => Type::Json,
            _ => return Err(invalid()),
        },
        _ => match t.form()? {
            ("Result", [t]) => Type::Outcome(Box::new(ground(t)?)),
            ("List", [t]) => Type::List(Box::new(ground(t)?)),
            ("Map", [t]) => Type::Map(Box::new(ground(t)?)),
            ("Pair", [a, b]) => Type::Pair(Box::new(ground(a)?), Box::new(ground(b)?)),
            ("Fn", [args, r]) => Type::Fn(
                args.list()?.iter().map(ground).collect::<Result<_>>()?,
                Box::new(ground(r)?),
            ),
            _ => return Err(invalid()),
        },
    })
}
pub fn parse_value(s: &str) -> Result<Value> {
    value(&one(s)?).map_err(|_| invalid())
}
pub fn parse_type(s: &str) -> Result<Type> {
    ground(&one(s)?).map_err(|_| invalid())
}
fn bit(v: bool) -> &'static str {
    if v {
        "#t"
    } else {
        "#f"
    }
}
fn encode_datum(d: &Datum) -> String {
    use std::fmt::Write;
    d.render("(cons ", " ", ")", |v, out| match v {
        Datum::Nil => out.push_str("nil"),
        Datum::Bool(b) => write!(out, "(bool {})", bit(*b)).unwrap(),
        Datum::Sym(s) => write!(out, "(sym {s})").unwrap(),
        Datum::Num(n) => write!(out, "(num {n})").unwrap(),
        Datum::Cons(..) => unreachable!(),
    })
}
pub fn encode(v: &Value) -> Result<String> {
    Ok(match v {
        Value::Unit => "unit".into(),
        Value::Bool(b) => format!("(boolean {})", bit(*b)),
        Value::I64(n) => format!("(i64 {n:+})"),
        Value::F64(n) => format!("(f64 \"{}\")", n.value()),
        Value::Date(d) => format!("(date \"{d}\")"),
        Value::U32(n) => format!("(word {n})"),
        Value::Symbol(s) => format!("(symbol {s})"),
        Value::String(s) => format!("(string {})", risp_kernel::string_literal(s)),
        Value::Bytes(v) => format!("(bytes \"{}\")", risp_kernel::binary::hex(v)),
        Value::Json(j) => format!("(json {})", risp_kernel::string_literal(&j.encode())),
        Value::Datum(d) => format!("(datum {})", encode_datum(d)),
        Value::Success(v) => format!("(ok {})", encode(v)?),
        Value::Failure(msg) => format!("(err (string {}))", risp_kernel::string_literal(msg)),
        Value::List(xs) => {
            let mut out = String::from("(list");
            for v in xs {
                out.push(' ');
                out.push_str(&encode(v)?);
            }
            out.push(')');
            out
        }
        Value::Map(xs) => {
            use std::fmt::Write;
            let mut out = String::from("(map");
            for (k, v) in xs {
                write!(
                    out,
                    " ((string {}) {})",
                    risp_kernel::string_literal(k),
                    encode(v)?
                )
                .unwrap();
            }
            out.push(')');
            out
        }
        Value::Pair(a, b) => format!("(pair {} {})", encode(a)?, encode(b)?),
        _ => return Err(invalid()),
    })
}

/// Canonical type syntax in portable trace requests.
pub fn encode_type(t: &Type) -> String {
    match t {
        Type::Outcome(t) => format!("(Result {})", encode_type(t)),
        Type::List(t) => format!("(List {})", encode_type(t)),
        Type::Map(t) => format!("(Map {})", encode_type(t)),
        Type::Pair(a, b) => format!("(Pair {} {})", encode_type(a), encode_type(b)),
        Type::Cont(a, r) => format!("(Cont {} {})", encode_type(a), encode_type(r)),
        Type::Fn(params, r) => format!(
            "(Fn ({}) {})",
            params.iter().map(encode_type).collect::<Vec<_>>().join(" "),
            encode_type(r)
        ),
        Type::Var(s) => s.clone(),
        Type::Unit => "Unit".into(),
        Type::Bool => "Bool".into(),
        Type::U32 => "U32".into(),
        Type::I64 => "I64".into(),
        Type::F64 => "F64".into(),
        Type::Date => "Date".into(),
        Type::Symbol => "Symbol".into(),
        Type::String => "String".into(),
        Type::Bytes => "Bytes".into(),
        Type::Json => "Json".into(),
        Type::Datum => "Datum".into(),
    }
}
