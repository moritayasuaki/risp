//! Typed script interfaces for regexes and the standard library adapters.
use crate::{service_codec, text_regex, Type, Value};

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum ScriptLibrary {
    Binary,
    Regex,
    Services,
}

pub fn script_library(name: &str) -> Option<ScriptLibrary> {
    Some(match name {
        "regex-test" | "regex-find" | "regex-find-all" | "regex-replace" | "regex-split" => {
            ScriptLibrary::Regex
        }
        "http-transport"
        | "sqlite-transport"
        | "try-http-transport"
        | "try-sqlite-transport"
        | "http-curl-args"
        | "http-decode-fields"
        | "http-decode-response"
        | "sqlite-driver-args"
        | "sqlite-decode-response" => ScriptLibrary::Services,
        s if crate::byte_ops::signature(s).is_some() => ScriptLibrary::Binary,
        _ => return None,
    })
}

fn pair(a: Type, b: Type) -> Type {
    Type::Pair(Box::new(a), Box::new(b))
}
fn strings() -> Type {
    Type::List(Box::new(Type::String))
}
pub(crate) fn outcome(t: Type) -> Type {
    pair(Type::Bool, pair(t, Type::String))
}

pub(crate) fn signature(name: &str) -> Option<(Vec<Type>, Type)> {
    use Type::{Bool, String as S};
    Some(match name {
        "regex-test" => (vec![S, S], outcome(Bool)),
        "regex-find" | "regex-find-all" | "regex-split" => (vec![S, S], outcome(strings())),
        "regex-replace" => (vec![S, S, S], outcome(S)),
        "http-curl-args" => (vec![S, S, Type::Map(Box::new(S)), S], outcome(strings())),
        "sqlite-driver-args" => (vec![S, S, S, S], strings()),
        "http-decode-fields" => (
            vec![outcome(pair(Type::U32, pair(S, S)))],
            outcome(pair(Type::U32, pair(Type::Json, S))),
        ),
        "http-decode-response" | "sqlite-decode-response" => (
            vec![outcome(pair(Type::U32, pair(S, S)))],
            outcome(Type::Json),
        ),
        _ => return crate::byte_ops::signature(name),
    })
}

fn as_string(v: Value) -> Option<String> {
    if let Value::String(s) = v {
        Some(s)
    } else {
        None
    }
}
fn unpair(v: Value) -> Option<(Value, Value)> {
    if let Value::Pair(a, b) = v {
        Some((*a, *b))
    } else {
        None
    }
}
fn child(v: Value) -> Option<service_codec::Child> {
    let (Value::Bool(ok), rest) = unpair(v)? else {
        return None;
    };
    let (v, Value::String(diag)) = unpair(rest)? else {
        return None;
    };
    let (Value::U32(status), streams) = unpair(v)? else {
        return None;
    };
    let (Value::String(out), Value::String(err)) = unpair(streams)? else {
        return None;
    };
    Some((ok, ((status, (out, err)), diag)))
}
fn list(xs: Vec<String>) -> Value {
    Value::List(xs.into_iter().map(Value::String).collect())
}
pub(crate) fn tagged<T>((ok, (v, err)): (bool, (T, String)), f: impl FnOnce(T) -> Value) -> Value {
    Value::Pair(
        Box::new(Value::Bool(ok)),
        Box::new(Value::Pair(Box::new(f(v)), Box::new(Value::String(err)))),
    )
}

pub(crate) fn evaluate(name: &str, args: Vec<Value>) -> Option<Value> {
    if name.starts_with("bytes-") {
        return crate::byte_ops::evaluate(name, args);
    }
    let mut xs = args.into_iter();
    let mut text = || as_string(xs.next()?);
    Some(match name {
        "regex-test" => tagged(text_regex::regex_test(text()?, text()?), Value::Bool),
        "regex-find" => tagged(text_regex::regex_find(text()?, text()?), list),
        "regex-find-all" => tagged(text_regex::regex_find_all(text()?, text()?), list),
        "regex-split" => tagged(text_regex::regex_split(text()?, text()?), list),
        "regex-replace" => tagged(
            text_regex::regex_replace(text()?, text()?, text()?),
            Value::String,
        ),
        "sqlite-driver-args" => list(service_codec::sqlite_driver_args(
            text()?,
            text()?,
            text()?,
            text()?,
        )),
        "http-curl-args" => {
            let method = text()?;
            let url = text()?;
            let Value::Map(headers) = xs.next()? else {
                return None;
            };
            let headers = headers
                .into_iter()
                .map(|(k, v)| Some((k, as_string(v)?)))
                .collect::<Option<_>>()?;
            tagged(
                service_codec::http_curl_args(method, url, headers, as_string(xs.next()?)?),
                list,
            )
        }
        "http-decode-fields" => tagged(
            service_codec::http_decode_fields(child(xs.next()?)?),
            |(status, (headers, body))| {
                Value::Pair(
                    Box::new(Value::U32(status)),
                    Box::new(Value::Pair(
                        Box::new(Value::Json(headers)),
                        Box::new(Value::String(body)),
                    )),
                )
            },
        ),
        "http-decode-response" => tagged(
            service_codec::http_decode_response(child(xs.next()?)?),
            Value::Json,
        ),
        "sqlite-decode-response" => tagged(
            service_codec::sqlite_decode_response(child(xs.next()?)?),
            Value::Json,
        ),
        _ => return None,
    })
}
