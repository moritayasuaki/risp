//! Value operations used by scripts. Collection updates consume the collection,
//! and query operands read their source places without moving them.
use crate::{format_ops, Expr, ExprNode, Place, Type, Value};
use std::collections::BTreeMap;
use std::path::Path;

pub fn is_script_primitive(op: &str) -> bool {
    matches!(op, "list" | "map-empty") || arity(op).is_some()
}

pub(crate) fn arity(op: &str) -> Option<usize> {
    if let Some(operation) = crate::ListOp::from_name(op) {
        return Some(operation.arity());
    }
    if let Some((params, _)) = crate::library_ops::signature(op) {
        return Some(params.len());
    }
    if crate::RecordFormat::operation(op).is_some() {
        return Some(2);
    }
    if let Some((params, _)) = crate::numeric_ops::signature(op) {
        return Some(params.len());
    }
    Some(match op {
        "string-trim" | "string-tail" | "parse-u32" | "format-u32" | "list-len" | "map-len"
        | "map-keys" | "path-name" | "path-parent" => 1,
        "string-equal" | "string-contains" | "string-concat" | "string-split" | "string-join"
        | "path-join" | "list-push" | "map-has" => 2,
        "map-put" | "map-get-or" | "list-get-or" => 3,
        _ => return format_ops::signature(op).map(|(params, _)| params.len()),
    })
}

pub fn inspects(op: &str, i: usize) -> bool {
    if let Some(operation) = crate::ListOp::from_name(op) {
        // Snapshot the list for map/filter/sort, and move the fold accumulator.
        return operation != crate::ListOp::Fold || i != 1;
    }
    match op {
        "map-put" | "list-push" => false,
        "bytes-concat" => i != 0,
        "map-get-or" | "list-get-or" => i < 2,
        _ => true,
    }
}

/// A sequence of simple operands cannot invalidate the first collection place.
/// Borrowing it avoids a full collection clone on each lookup in a script loop.
pub fn collection_read<'a>(op: &str, args: &'a [Expr]) -> Option<&'a Place> {
    if !matches!(
        op,
        "http-status"
            | "http-headers"
            | "http-body"
            | "bytes-len"
            | "bytes-at"
            | "bytes-slice"
            | "list-len"
            | "list-get-or"
            | "map-len"
            | "map-get-or"
            | "map-has"
            | "map-keys"
    ) {
        return None;
    }
    let (first, rest) = args.split_first()?;
    let ExprNode::Place(place, true) = &first.node else {
        return None;
    };
    rest.iter()
        .all(|arg| match &arg.node {
            ExprNode::Literal(_) => true,
            ExprNode::Place(other, copy) => *copy || other.root != place.root,
            _ => false,
        })
        .then_some(place)
}

pub(crate) fn inspect_collection(op: &str, collection: &Value, rest: Vec<Value>) -> Option<Value> {
    use Value::{Bool, List, Map, String as Str, U32};
    if let Value::Bytes(v) = collection {
        return crate::byte_ops::inspect(op, v, &rest);
    }
    if let Value::Pair(status, fields) = collection {
        let Value::Pair(headers, body) = fields.as_ref() else {
            return None;
        };
        return Some(
            match op {
                "http-status" => status.as_ref(),
                "http-headers" => headers.as_ref(),
                "http-body" => body.as_ref(),
                _ => return None,
            }
            .clone(),
        );
    }
    let mut args = rest.into_iter();
    Some(match (op, collection, args.next(), args.next()) {
        ("list-len", List(xs), None, None) => U32(xs.len() as u32),
        ("map-len", Map(xs), None, None) => U32(xs.len() as u32),
        ("map-has", Map(xs), Some(Str(k)), None) => Bool(xs.contains_key(&k)),
        ("map-keys", Map(xs), None, None) => List(xs.keys().cloned().map(Str).collect()),
        ("list-get-or", List(xs), Some(U32(i)), Some(v)) => {
            xs.get(i as usize).cloned().unwrap_or(v)
        }
        ("map-get-or", Map(xs), Some(Str(k)), Some(v)) => xs.get(&k).cloned().unwrap_or(v),
        _ => return None,
    })
}

pub(crate) fn result_type(op: &str, args: &[Type]) -> Option<Type> {
    if let Some(operation) = crate::ListOp::from_name(op) {
        return operation.result_type(args);
    }
    if let Some((params, result)) = crate::library_ops::signature(op) {
        return (args == params).then_some(result);
    }
    if let Some((expected, result)) = crate::numeric_ops::signature(op) {
        return (expected == args).then_some(result);
    }
    use Type::{Bool, List, Map, Pair, String as Str, U32};
    if let Some(format) = crate::RecordFormat::operation(op) {
        let [Str, Type::Fn(params, result)] = args else {
            return None;
        };
        let item = match format {
            crate::RecordFormat::Csv => List(Box::new(Str)),
            _ => Type::Json,
        };
        if params.as_slice() != [item] || !matches!(**result, Type::Bool | Type::Unit) {
            return None;
        }
        return Some(if op.starts_with("try-") {
            Pair(
                Box::new(Bool),
                Box::new(Pair(Box::new(Type::Unit), Box::new(Str))),
            )
        } else {
            Type::Unit
        });
    }
    Some(match (op, args) {
        ("string-equal" | "string-contains", [Str, Str]) => Bool,
        ("string-concat" | "path-join", [Str, Str]) => Str,
        ("string-trim" | "string-tail" | "path-name" | "path-parent", [Str]) => Str,
        ("parse-u32", [Str]) => Pair(Box::new(Bool), Box::new(U32)),
        ("format-u32", [U32]) => Str,
        ("string-split", [Str, Str]) => List(Box::new(Str)),
        ("string-join", [List(t), Str]) if **t == Str => Str,
        ("list-len", [List(_)]) | ("map-len", [Map(_)]) => U32,
        ("list-push", [List(t), v]) if **t == *v => List(t.clone()),
        ("list-get-or", [List(t), U32, v]) if **t == *v => v.clone(),
        ("map-get-or", [Map(t), Str, v]) if **t == *v => v.clone(),
        ("map-put", [Map(t), Str, v]) if **t == *v => Map(t.clone()),
        ("map-has", [Map(_), Str]) => Bool,
        ("map-keys", [Map(_)]) => List(Box::new(Str)),
        _ => {
            let (params, r) = format_ops::signature(op)?;
            if params != args {
                return None;
            }
            r
        }
    })
}

pub(crate) fn evaluate(op: &str, args: Vec<Value>) -> Option<Value> {
    if crate::script_library(op).is_some() {
        return crate::library_ops::evaluate(op, args);
    }
    use Value::{Bool, List, Map, Pair, String as Str, U32};
    if crate::is_numeric_op(op) {
        return crate::numeric_ops::evaluate(op, args);
    }
    // Consume operands once. Updates can reuse their allocation and get-or
    // also moves the selected value out of this operation's owned snapshot.
    if op == "list" {
        return Some(List(args));
    }
    if op == "map-empty" {
        return Some(Map(BTreeMap::new()));
    }
    if matches!(op, "http-status" | "http-headers" | "http-body") {
        let Value::Pair(status, fields) = args.into_iter().next()? else {
            return None;
        };
        let Value::Pair(headers, body) = *fields else {
            return None;
        };
        return Some(match op {
            "http-status" => *status,
            "http-headers" => *headers,
            _ => *body,
        });
    }
    if op.starts_with("json-") || op.starts_with("csv-") {
        return format_ops::evaluate(op, args);
    }
    let mut values = args.into_iter();
    let first = values.next()?;
    Some(match (op, first, values.next(), values.next()) {
        ("string-equal", Str(a), Some(Str(b)), None) => Bool(a == b),
        ("string-contains", Str(a), Some(Str(b)), None) => Bool(a.contains(&b)),
        ("string-concat", Str(mut a), Some(Str(b)), None) => {
            a.push_str(&b);
            Str(a)
        }
        ("string-trim", Str(a), None, None) => Str(a.trim().to_owned()),
        ("string-tail", Str(a), None, None) => Str(a.chars().skip(1).collect()),
        ("string-split", Str(a), Some(Str(b)), None) => {
            List(a.split(&b).map(|s| Str(s.to_owned())).collect())
        }
        ("string-join", List(xs), Some(Str(sep)), None) => {
            let parts = xs
                .into_iter()
                .map(|v| match v {
                    Str(s) => Some(s),
                    _ => None,
                })
                .collect::<Option<Vec<_>>>()?;
            Str(parts.join(&sep))
        }
        ("parse-u32", Str(s), None, None) => {
            let n = s.parse::<u32>().ok();
            Pair(
                Box::new(Bool(n.is_some())),
                Box::new(U32(n.unwrap_or_default())),
            )
        }
        ("format-u32", U32(n), None, None) => Str(n.to_string()),
        ("path-join", Str(p), Some(Str(q)), None) => {
            Str(Path::new(&p).join(q).to_string_lossy().into_owned())
        }
        ("path-name", Str(p), None, None) => Str(Path::new(&p)
            .file_name()
            .and_then(|n| n.to_str())
            .unwrap_or("")
            .to_owned()),
        ("path-parent", Str(p), None, None) => Str(Path::new(&p)
            .parent()
            .and_then(|n| n.to_str())
            .unwrap_or("")
            .to_owned()),
        ("list-len", List(xs), None, None) => U32(xs.len() as u32),
        ("list-push", List(mut xs), Some(v), None) => {
            xs.push(v);
            List(xs)
        }
        ("list-get-or", List(mut xs), Some(U32(i)), Some(default)) => {
            if (i as usize) < xs.len() {
                xs.swap_remove(i as usize)
            } else {
                default
            }
        }
        ("map-len", Map(xs), None, None) => U32(xs.len() as u32),
        ("map-has", Map(xs), Some(Str(k)), None) => Bool(xs.contains_key(&k)),
        ("map-get-or", Map(mut xs), Some(Str(k)), Some(default)) => {
            xs.remove(&k).unwrap_or(default)
        }
        ("map-put", Map(mut xs), Some(Str(k)), Some(v)) => {
            xs.insert(k, v);
            Map(xs)
        }
        ("map-keys", Map(xs), None, None) => List(xs.into_keys().map(Str).collect()),
        _ => return None,
    })
}
