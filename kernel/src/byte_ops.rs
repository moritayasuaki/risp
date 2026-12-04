//! Typed bridge between Risp values and the packed byte buffer operations.
use crate::{
    binary,
    library_ops::{outcome, tagged},
    Type, Value,
};

pub(super) fn signature(op: &str) -> Option<(Vec<Type>, Type)> {
    use Type::{Bytes, List, String, I64, U32};
    let words = || List(Box::new(U32));
    Some(match op {
        "bytes-from-hex" => (vec![String], outcome(Bytes)),
        "bytes-to-hex" => (vec![Bytes], String),
        "bytes-from-utf8" => (vec![String], Bytes),
        "bytes-to-utf8" => (vec![Bytes], outcome(String)),
        "bytes-from-list" => (vec![words()], outcome(Bytes)),
        "bytes-to-list" => (vec![Bytes], words()),
        "bytes-concat" => (vec![Bytes, Bytes], Bytes),
        "bytes-len" => (vec![Bytes], I64),
        "bytes-at" => (vec![Bytes, I64], outcome(U32)),
        "bytes-slice" => (vec![Bytes, I64, I64], outcome(Bytes)),
        _ => return None,
    })
}

pub(super) fn inspect(op: &str, bytes: &[u8], args: &[Value]) -> Option<Value> {
    use Value::{Bytes, I64, U32};
    Some(match (op, args) {
        ("bytes-len", []) => I64(binary::bytes_len(bytes)),
        ("bytes-at", [I64(i)]) => tagged(binary::bytes_at(bytes, *i), U32),
        ("bytes-slice", [I64(a), I64(z)]) => tagged(binary::bytes_slice(bytes, *a, *z), Bytes),
        _ => return None,
    })
}

pub(super) fn evaluate(op: &str, args: Vec<Value>) -> Option<Value> {
    use Value::{Bytes, List, String, U32};
    let mut args = args.into_iter();
    Some(match (op, args.next()?) {
        ("bytes-from-hex", String(s)) => tagged(binary::bytes_from_hex(s), Bytes),
        ("bytes-from-utf8", String(s)) => Bytes(binary::bytes_from_utf8(s)),
        ("bytes-to-hex", Bytes(b)) => String(binary::bytes_to_hex(b)),
        ("bytes-to-utf8", Bytes(b)) => tagged(binary::bytes_to_utf8(b), String),
        ("bytes-from-list", List(xs)) => {
            let words = xs
                .into_iter()
                .map(|v| match v {
                    U32(n) => Some(n),
                    _ => None,
                })
                .collect::<Option<_>>()?;
            tagged(binary::bytes_from_list(words), Bytes)
        }
        ("bytes-to-list", Bytes(b)) => {
            List(binary::bytes_to_list(b).into_iter().map(U32).collect())
        }
        ("bytes-concat", Bytes(a)) => {
            let Bytes(b) = args.next()? else {
                return None;
            };
            Bytes(binary::bytes_concat(a, b))
        }
        (_, Bytes(b)) => inspect(op, &b, args.as_slice())?,
        _ => return None,
    })
}
