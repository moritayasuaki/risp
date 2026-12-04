// This module is also embedded verbatim in standalone restricted executables.
use std::fmt::Write as _;
use std::io::{self, Write};

pub fn json_string(text: &str) -> String {
    let mut escaped = String::from("\"");
    for ch in text.chars() {
        match ch {
            '"' => escaped.push_str("\\\""),
            '\\' => escaped.push_str("\\\\"),
            '\n' => escaped.push_str("\\n"),
            '\t' => escaped.push_str("\\t"),
            '\r' => escaped.push_str("\\r"),
            c if c < ' ' => write!(escaped, "\\u{:04x}", c as u32).unwrap(),
            _ => escaped.push(ch),
        }
    }
    escaped.push('"');
    escaped
}

pub fn json(
    code: &str,
    class: &str,
    message: &str,
    offset: usize,
    site: Option<(&str, usize, usize)>,
) -> String {
    let location = match site {
        Some((file, line, column)) => {
            format!(
                r#""file":{},"line":{line},"column":{column}"#,
                json_string(file)
            )
        }
        None => r#""file":null,"line":null,"column":null"#.into(),
    };
    format!(
        r#"{{"version":1,"ok":false,"code":{},"class":{},"message":{},"offset":{offset},{location}}}"#,
        json_string(code),
        json_string(class),
        json_string(message)
    )
}

pub fn denial(offset: usize, site: Option<(&str, usize, usize)>, reason: &str, machine: bool) {
    if machine {
        let record = json(
            "risp.permission.denied",
            "PermissionDenied",
            reason,
            offset,
            site,
        );
        let _ = writeln!(io::stdout().lock(), "{record}");
    } else {
        let mut stream = io::stderr().lock();
        match site {
            Some((file, line, col)) => {
                let _ = writeln!(stream, "{file}:{line}:{col}: {reason}");
            }
            None => {
                let _ = writeln!(stream, "at byte {offset}: {reason}");
            }
        }
    }
}
