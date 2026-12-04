//! Data codecs shared by the interpreter and the standalone Rust target.
use std::collections::BTreeMap;
use std::fmt::Write;

/// JSON numbers retain their exact decimal spelling, including large exponents.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Json(pub(crate) Data);

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) enum Data {
    #[default]
    Null,
    Bool(bool),
    Number(String),
    Text(String),
    Array(Vec<Json>),
    Object(BTreeMap<String, Json>),
}

pub type Decoded<T> = (bool, (T, String));

fn decoded<T: Default>(r: Result<T, String>) -> Decoded<T> {
    match r {
        Ok(value) => (true, (value, String::new())),
        Err(reason) => (false, (T::default(), reason)),
    }
}

pub(super) const MAX_JSON_DEPTH: usize = 128;

struct Parser<'a> {
    s: &'a str,
    pos: usize,
}

impl Parser<'_> {
    fn peek(&self) -> Option<u8> {
        self.s.as_bytes().get(self.pos).copied()
    }

    fn error(&self, reason: &str) -> String {
        format!("JSON at byte {}: {reason}", self.pos)
    }

    fn take(&mut self, ch: u8) -> bool {
        if self.peek() == Some(ch) {
            self.pos += 1;
            true
        } else {
            false
        }
    }

    fn space(&mut self) {
        while matches!(self.peek(), Some(b' ' | b'\n' | b'\r' | b'\t')) {
            self.pos += 1;
        }
    }

    fn hex(&mut self) -> Result<u32, String> {
        let mut code = 0;
        for _ in 0..4 {
            let digit = self
                .peek()
                .and_then(|b| char::from(b).to_digit(16))
                .ok_or_else(|| self.error("expected four hex digits"))?;
            code = code * 16 + digit;
            self.pos += 1;
        }
        Ok(code)
    }

    fn string(&mut self) -> Result<String, String> {
        if !self.take(b'"') {
            return Err(self.error("expected a quoted string"));
        }
        let mut out = String::new();
        loop {
            match self.peek() {
                None => return Err(self.error("unterminated string")),
                Some(0..=31) => return Err(self.error("unescaped control character")),
                Some(b'"') => {
                    self.pos += 1;
                    return Ok(out);
                }
                Some(b'\\') => {
                    self.pos += 1;
                    let escaped = self.peek().ok_or_else(|| self.error("incomplete escape"))?;
                    self.pos += 1;
                    out.push(match escaped {
                        b'"' | b'\\' | b'/' => char::from(escaped),
                        b'b' => '\x08',
                        b'f' => '\x0c',
                        b'n' => '\n',
                        b'r' => '\r',
                        b't' => '\t',
                        b'u' => {
                            let mut code = self.hex()?;
                            if (0xd800..=0xdbff).contains(&code) {
                                if !self.take(b'\\') || !self.take(b'u') {
                                    return Err(self.error("missing low surrogate"));
                                }
                                let low = self.hex()?;
                                if !(0xdc00..=0xdfff).contains(&low) {
                                    return Err(self.error("invalid low surrogate"));
                                }
                                code = 0x10000 + ((code - 0xd800) << 10) + low - 0xdc00;
                            }
                            char::from_u32(code).ok_or_else(|| self.error("unpaired surrogate"))?
                        }
                        _ => return Err(self.error("invalid escape")),
                    });
                }
                Some(_) => {
                    let c = self.s[self.pos..]
                        .chars()
                        .next()
                        .expect("current UTF-8 scalar");
                    self.pos += c.len_utf8();
                    out.push(c);
                }
            }
        }
    }

    fn digits(&mut self) -> Result<(), String> {
        let start = self.pos;
        while self.peek().is_some_and(|b| b.is_ascii_digit()) {
            self.pos += 1;
        }
        if self.pos == start {
            Err(self.error("expected digit"))
        } else {
            Ok(())
        }
    }

    fn number(&mut self) -> Result<Json, String> {
        let start = self.pos;
        self.take(b'-');
        if !self.take(b'0') {
            self.digits()?;
        }
        if self.take(b'.') {
            self.digits()?;
        }
        if self.take(b'e') || self.take(b'E') {
            if !self.take(b'-') {
                self.take(b'+');
            }
            self.digits()?;
        }
        Ok(Json(Data::Number(self.s[start..self.pos].into())))
    }

    fn value(&mut self, depth: usize) -> Result<Json, String> {
        self.space();
        if depth > MAX_JSON_DEPTH {
            return Err(self.error("nesting limit exceeded"));
        }
        match self.peek() {
            Some(b'"') => Ok(Json(Data::Text(self.string()?))),
            Some(b'-' | b'0'..=b'9') => self.number(),
            Some(b'[') => {
                self.pos += 1;
                self.space();
                let mut items = Vec::new();
                if !self.take(b']') {
                    loop {
                        items.push(self.value(depth + 1)?);
                        self.space();
                        if self.take(b']') {
                            break;
                        }
                        if !self.take(b',') {
                            return Err(self.error("expected ',' or ']'"));
                        }
                    }
                }
                Ok(Json(Data::Array(items)))
            }
            Some(b'{') => {
                self.pos += 1;
                self.space();
                let mut items = BTreeMap::new();
                if !self.take(b'}') {
                    loop {
                        self.space();
                        let key = self.string()?;
                        self.space();
                        if !self.take(b':') {
                            return Err(self.error("expected ':'"));
                        }
                        items.insert(key, self.value(depth + 1)?);
                        self.space();
                        if self.take(b'}') {
                            break;
                        }
                        if !self.take(b',') {
                            return Err(self.error("expected ',' or '}'"));
                        }
                    }
                }
                Ok(Json(Data::Object(items)))
            }
            _ => {
                for (word, value) in [
                    ("true", Data::Bool(true)),
                    ("false", Data::Bool(false)),
                    ("null", Data::Null),
                ] {
                    if self.s[self.pos..].starts_with(word) {
                        self.pos += word.len();
                        return Ok(Json(value));
                    }
                }
                Err(self.error("expected value"))
            }
        }
    }
}

pub fn parse(s: &str) -> Result<Json, String> {
    parse_at_depth(s, 0)
}

pub(super) fn parse_at_depth(s: &str, depth: usize) -> Result<Json, String> {
    let mut p = Parser { s, pos: 0 };
    let v = p.value(depth)?;
    p.space();
    if p.peek().is_some() {
        return Err(p.error("trailing input"));
    }
    Ok(v)
}

pub fn json_parse(s: String) -> Decoded<Json> {
    decoded(parse(&s))
}
pub fn json_null() -> Json {
    Json::default()
}
pub fn json_string(s: String) -> Json {
    Json(Data::Text(s))
}
pub fn json_bool(b: bool) -> Json {
    Json(Data::Bool(b))
}
pub fn json_array(xs: Vec<Json>) -> Json {
    Json(Data::Array(xs))
}
pub fn json_object(xs: BTreeMap<String, Json>) -> Json {
    Json(Data::Object(xs))
}
pub fn json_number(s: String) -> Decoded<Json> {
    let mut p = Parser { s: &s, pos: 0 };
    decoded(p.number().and_then(|v| {
        if p.peek().is_none() {
            Ok(v)
        } else {
            Err(p.error("trailing characters in number"))
        }
    }))
}

pub fn json_kind(v: Json) -> String {
    match v.0 {
        Data::Null => "null",
        Data::Bool(_) => "boolean",
        Data::Number(_) => "number",
        Data::Text(_) => "string",
        Data::Array(_) => "array",
        Data::Object(_) => "object",
    }
    .into()
}
pub fn json_get(v: Json, key: String) -> (bool, Json) {
    if let Data::Object(mut m) = v.0 {
        if let Some(x) = m.remove(&key) {
            return (true, x);
        }
    }
    (false, Json::default())
}

macro_rules! projection {
    ($name:ident, $case:ident, $ty:ty) => {
        pub fn $name(v: Json) -> (bool, $ty) {
            match v.0 {
                Data::$case(x) => (true, x),
                _ => (false, Default::default()),
            }
        }
    };
}
projection!(json_as_string, Text, String);
projection!(json_as_number, Number, String);
projection!(json_as_bool, Bool, bool);
projection!(json_as_array, Array, Vec<Json>);
projection!(json_as_object, Object, BTreeMap<String, Json>);

fn quote(out: &mut String, s: &str) {
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\x08' => out.push_str("\\b"),
            '\x0c' => out.push_str("\\f"),
            '\0'..='\x1f' => write!(out, "\\u{:04x}", ch as u32).unwrap(),
            _ => out.push(ch),
        }
    }
    out.push('"');
}

impl Json {
    fn write(&self, out: &mut String) {
        match &self.0 {
            Data::Null => out.push_str("null"),
            Data::Bool(b) => out.push_str(if *b { "true" } else { "false" }),
            Data::Text(s) => quote(out, s),
            Data::Number(n) => out.push_str(n),
            Data::Array(xs) => {
                out.push('[');
                for (i, x) in xs.iter().enumerate() {
                    if i != 0 {
                        out.push(',');
                    }
                    x.write(out);
                }
                out.push(']');
            }
            Data::Object(xs) => {
                out.push('{');
                for (i, (key, x)) in xs.iter().enumerate() {
                    if i != 0 {
                        out.push(',');
                    }
                    quote(out, key);
                    out.push(':');
                    x.write(out);
                }
                out.push('}');
            }
        }
    }

    pub fn encode(&self) -> String {
        let mut out = String::new();
        self.write(&mut out);
        out
    }
}
pub fn json_stringify(v: Json) -> String {
    v.encode()
}

fn csv_rows(s: &str) -> Result<Vec<Vec<String>>, String> {
    let mut rows = Vec::new();
    let mut chars = s.char_indices().peekable();
    while chars.peek().is_some() {
        let mut row = Vec::new();
        if let Some((_, newline)) = chars.next_if(|(_, c)| matches!(c, '\r' | '\n')) {
            if newline == '\r' {
                chars.next_if(|(_, c)| *c == '\n');
            }
            rows.push(row);
            continue;
        }
        loop {
            let mut field = String::new();
            if chars.next_if(|(_, c)| *c == '"').is_some() {
                loop {
                    match chars.next() {
                        Some((_, '"')) if chars.next_if(|(_, c)| *c == '"').is_some() => {
                            field.push('"')
                        }
                        Some((_, '"')) => break,
                        Some((_, c)) => field.push(c),
                        None => {
                            return Err(format!(
                                "CSV at byte {}: unterminated quoted field",
                                s.len()
                            ))
                        }
                    }
                }
            } else {
                while let Some((pos, c)) = chars.next_if(|(_, c)| !matches!(c, ',' | '\r' | '\n')) {
                    if c == '"' {
                        return Err(format!("CSV at byte {pos}: quote in unquoted field"));
                    }
                    field.push(c);
                }
            }
            row.push(field);
            match chars.next() {
                Some((_, ',')) => continue,
                Some((_, '\r')) => {
                    chars.next_if(|(_, c)| *c == '\n');
                }
                Some((_, '\n')) | None => {}
                Some((i, _)) => {
                    return Err(format!(
                        "CSV at byte {i}: expected delimiter after closing quote"
                    ))
                }
            }
            break;
        }
        rows.push(row);
    }
    Ok(rows)
}

pub fn csv_parse(s: String) -> Decoded<Vec<Vec<String>>> {
    decoded(csv_rows(&s))
}
pub fn csv_stringify(rows: Vec<Vec<String>>) -> String {
    let mut out = String::new();
    for row in rows {
        let single_empty_field = row.len() == 1 && row[0].is_empty();
        for (i, field) in row.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            if single_empty_field || field.contains([',', '"', '\r', '\n']) {
                out.push('"');
                out.push_str(&field.replace('"', "\"\""));
                out.push('"');
            } else {
                out.push_str(field);
            }
        }
        out.push_str("\r\n");
    }
    out
}
