//! Typed Risp interfaces to the shared data codecs.
use crate::{formats, Type, Value};

fn pair(a: Type, b: Type) -> Type {
    Type::Pair(Box::new(a), Box::new(b))
}
fn list(a: Type) -> Type {
    Type::List(Box::new(a))
}

pub(crate) fn signature(name: &str) -> Option<(Vec<Type>, Type)> {
    use Type::{Bool, Json, String};
    let flag = |ty| pair(Bool, ty);
    let decoded = |ty| flag(pair(ty, String));
    Some(match name {
        "http-status" | "http-headers" | "http-body" => {
            let response = pair(Type::U32, pair(Json, String));
            let field = match name {
                "http-status" => Type::U32,
                "http-headers" => Json,
                _ => String,
            };
            (vec![response], field)
        }
        "json-parse" | "json-number" => (vec![String], decoded(Json)),
        "json-stringify" | "json-kind" => (vec![Json], String),
        "json-string" => (vec![String], Json),
        "json-bool" => (vec![Bool], Json),
        "json-null" => (vec![], Json),
        "json-array" => (vec![list(Json)], Json),
        "json-object" => (vec![Type::Map(Box::new(Json))], Json),
        "json-get" => (vec![Json, String], flag(Json)),
        "json-as-string" | "json-as-number" => (vec![Json], flag(String)),
        "json-as-bool" => (vec![Json], flag(Bool)),
        "json-as-array" => (vec![Json], flag(list(Json))),
        "json-as-object" => (vec![Json], flag(Type::Map(Box::new(Json)))),
        "csv-parse" => (vec![String], decoded(list(list(String)))),
        "csv-stringify" => (vec![list(list(String))], String),
        _ => return None,
    })
}
fn tagged(flag: bool, v: Value) -> Value {
    Value::Pair(Box::new(Value::Bool(flag)), Box::new(v))
}
fn projection<T>((flag, val): (bool, T), f: impl FnOnce(T) -> Value) -> Value {
    tagged(flag, f(val))
}
fn result<T>((flag, (value, msg)): formats::Decoded<T>, f: impl FnOnce(T) -> Value) -> Value {
    tagged(
        flag,
        Value::Pair(Box::new(f(value)), Box::new(Value::String(msg))),
    )
}

fn json_value(value: Value) -> Option<formats::Json> {
    if let Value::Json(json) = value {
        Some(json)
    } else {
        None
    }
}

fn csv_fields(value: Value) -> Option<Vec<String>> {
    let Value::List(fields) = value else {
        return None;
    };
    fields
        .into_iter()
        .map(|v| match v {
            Value::String(s) => Some(s),
            _ => None,
        })
        .collect()
}

pub(crate) fn evaluate(name: &str, args: Vec<Value>) -> Option<Value> {
    use Value::{Bool, Json, List, Map, String};
    let mut args = args.into_iter();
    Some(match (name, args.next(), args.next()) {
        ("json-parse", Some(String(s)), None) => result(formats::json_parse(s), Json),
        ("json-number", Some(String(s)), None) => result(formats::json_number(s), Json),
        ("json-stringify", Some(Json(j)), None) => String(formats::json_stringify(j)),
        ("json-kind", Some(Json(j)), None) => String(formats::json_kind(j)),
        ("json-string", Some(String(s)), None) => Json(formats::json_string(s)),
        ("json-bool", Some(Bool(b)), None) => Json(formats::json_bool(b)),
        ("json-null", None, None) => Json(formats::json_null()),
        ("json-as-bool", Some(Json(j)), None) => projection(formats::json_as_bool(j), Bool),
        ("json-as-string", Some(Json(j)), None) => projection(formats::json_as_string(j), String),
        ("json-as-number", Some(Json(j)), None) => projection(formats::json_as_number(j), String),
        ("json-get", Some(Json(j)), Some(String(k))) => projection(formats::json_get(j, k), Json),
        ("json-as-array", Some(Json(j)), None) => projection(formats::json_as_array(j), |xs| {
            List(xs.into_iter().map(Json).collect())
        }),
        ("json-as-object", Some(Json(j)), None) => projection(formats::json_as_object(j), |xs| {
            Map(xs.into_iter().map(|(k, v)| (k, Json(v))).collect())
        }),
        ("json-array", Some(List(xs)), None) => Json(formats::json_array(
            xs.into_iter().map(json_value).collect::<Option<_>>()?,
        )),
        ("json-object", Some(Map(xs)), None) => {
            let obj = xs
                .into_iter()
                .map(|(k, v)| Some((k, json_value(v)?)))
                .collect::<Option<_>>()?;
            Json(formats::json_object(obj))
        }
        ("csv-parse", Some(String(s)), None) => result(formats::csv_parse(s), |xs| {
            List(
                xs.into_iter()
                    .map(|row| List(row.into_iter().map(String).collect()))
                    .collect(),
            )
        }),
        ("csv-stringify", Some(List(rows)), None) => String(formats::csv_stringify(
            rows.into_iter().map(csv_fields).collect::<Option<_>>()?,
        )),
        _ => return None,
    })
}
