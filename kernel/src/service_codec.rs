//! Build literal argv for library transports and decode their replies.
use crate::formats::{self, Json};
use std::collections::BTreeMap;

pub type Decoded<T> = (bool, (T, String));
pub type Child = Decoded<(u32, (String, String))>;

fn decoded<T: Default>(r: Result<T, String>) -> Decoded<T> {
    match r {
        Ok(value) => (true, (value, String::new())),
        Err(error) => (false, (T::default(), error)),
    }
}

fn token(s: &str) -> bool {
    !s.is_empty()
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || b"!#$%&'*+-.^_`|~".contains(&b))
}

pub fn http_curl_args(
    method: String,
    url: String,
    headers: BTreeMap<String, String>,
    body: String,
) -> Decoded<Vec<String>> {
    decoded((|| {
        if !token(&method) {
            return Err("invalid HTTP method".into());
        }
        let Some((scheme, address)) = url.split_once("://") else {
            return Err("expected an http(s) URL".into());
        };
        if !(scheme.eq_ignore_ascii_case("http") || scheme.eq_ignore_ascii_case("https"))
            || address.is_empty()
            || url.chars().any(|c| c.is_control() || c == ' ')
        {
            return Err("expected an http(s) URL".into());
        }
        if body.contains('\0') {
            return Err("NUL in HTTP request body".into());
        }
        let mut args: Vec<String> = [
            "--disable",
            "--silent",
            "--show-error",
            "--globoff",
            "--proto",
            "=http,https",
            "--connect-timeout",
            "10",
            "--max-time",
            "30",
            "--write-out",
            "%{stderr}%{response_code} %{method}\\n%{header_json}",
        ]
        .into_iter()
        .map(String::from)
        .collect();
        let method = method.to_ascii_uppercase();
        if method == "HEAD" {
            if !body.is_empty() {
                return Err("HEAD request cannot have a body".into());
            }
            args.push("--head".into());
        } else {
            args.extend(["--request".into(), method]);
        }
        let default_agent = !headers.keys().any(|n| n.eq_ignore_ascii_case("user-agent"));
        for (name, value) in headers {
            if !token(&name) || value.bytes().any(|b| (b < 32 && b != b'\t') || b == 127) {
                return Err("invalid HTTP header name or value".into());
            }
            args.push("--header".into());
            args.push(if value.is_empty() {
                format!("{name};")
            } else {
                format!("{name}: {value}")
            });
        }
        if default_agent {
            args.extend(["--header".into(), "User-Agent: Risp/0.9".into()]);
        }
        if !body.is_empty() {
            args.extend(["--data-raw".into(), body]);
        }
        args.extend(["--url".into(), url]);
        Ok(args)
    })())
}

fn output(child: Child) -> Result<(String, String), String> {
    let (spawned, ((code, (out, err)), diag)) = child;
    if !spawned {
        return Err(diag);
    }
    if code != 0 {
        let reason = err.trim_end();
        return Err(if reason.is_empty() {
            format!("child exited with status {code}")
        } else {
            reason.to_owned()
        });
    }
    Ok((out, err))
}

pub type HttpFields = (u32, (Json, String));

fn response_fields(child: Child) -> Result<HttpFields, String> {
    let (body, meta) = output(child)?;
    let (first, header_text) = meta
        .split_once('\n')
        .ok_or("missing HTTP response metadata (curl 7.83+ required)")?;
    let (status, method) = first
        .split_once(' ')
        .ok_or("invalid HTTP response status")?;
    let code = status
        .parse::<u32>()
        .ok()
        .filter(|v| (100..=599).contains(v));
    let code = code
        .filter(|_| status.len() == 3)
        .ok_or_else(|| format!("invalid HTTP response status {status}"))?;
    let headers = formats::parse(header_text)?;
    if !matches!(headers.0, formats::Data::Object(_)) || !token(method) {
        return Err("invalid HTTP header metadata".into());
    }
    Ok((
        code,
        (
            headers,
            if method == "HEAD" {
                String::new()
            } else {
                body
            },
        ),
    ))
}

pub fn http_decode_fields(child: Child) -> Decoded<HttpFields> {
    decoded(response_fields(child))
}

pub fn http_decode_response(child: Child) -> Decoded<Json> {
    decoded(response_fields(child).map(|(status, (headers, body))| {
        formats::json_object(BTreeMap::from([
            (
                "status".into(),
                Json(formats::Data::Number(status.to_string())),
            ),
            ("headers".into(), headers),
            ("body".into(), formats::json_string(body)),
        ]))
    }))
}

pub fn sqlite_driver_args(
    path: String,
    mode: String,
    statement: String,
    params: String,
) -> Vec<String> {
    vec![
        "-I".into(),
        "-c".into(),
        super::SQLITE_DRIVER.into(),
        path,
        mode,
        statement,
        params,
    ]
}
pub fn sqlite_decode_response(child: Child) -> Decoded<Json> {
    decoded(output(child).and_then(|(out, _)| formats::parse(&out)))
}
