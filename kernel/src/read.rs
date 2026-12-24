use crate::{err, Error, Kind, Result};

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Tree {
    pub start: usize,
    pub end: usize,
    pub node: Node,
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Node {
    Atom(String),
    String(String),
    List(Vec<Tree>),
}
pub fn identifier(s: &str) -> bool {
    matches!(s, "u32->datum" | "symbol->datum" | "bool->datum")
        || (s
            .as_bytes()
            .first()
            .map_or(false, |c| c.is_ascii_alphabetic() || *c == b'_')
            && s.bytes()
                .all(|c| c.is_ascii_alphanumeric() || matches!(c, b'_' | b'-')))
}
pub fn word_literal(s: &str) -> Option<u32> {
    if s.bytes().all(|b| b.is_ascii_digit()) {
        s.parse().ok()
    } else {
        None
    }
}
pub(crate) fn valid_atom(s: &str) -> bool {
    identifier(s)
        || s.split_once('.')
            .is_some_and(|(family, op)| identifier(family) && identifier(op))
        || crate::numeric_literal(s).is_some()
        || matches!(s, "#t" | "#f")
        || word_literal(s).is_some()
}
impl Tree {
    pub fn atom(&self) -> Result<&str> {
        match &self.node {
            Node::Atom(a) => Ok(a),
            _ => Err(self.front("expected atom")),
        }
    }
    pub fn list(&self) -> Result<&[Tree]> {
        match &self.node {
            Node::List(xs) => Ok(xs),
            _ => Err(self.front("expected list")),
        }
    }
    pub fn form(&self) -> Result<(&str, &[Tree])> {
        let (h, t) = self
            .list()?
            .split_first()
            .ok_or_else(|| self.front("empty application"))?;
        Ok((h.atom()?, t))
    }
    pub(crate) fn front(&self, msg: impl Into<String>) -> Error {
        err(Kind::FrontError, self.start, msg)
    }
    pub(crate) fn bad(&self, msg: impl Into<String>) -> Error {
        err(Kind::StaticError, self.start, msg)
    }
}
/// Canonical spelling for a UTF-8 string in source and host values.
pub fn string_literal(text: &str) -> String {
    use std::fmt::Write;
    let mut out = String::from("\"");
    for ch in text.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if c.is_control() => write!(out, "\\u{{{:x}}}", c as u32).unwrap(),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

fn read_string(source: &str, start: usize) -> Result<(String, usize)> {
    let mut chars = source[start + 1..]
        .char_indices()
        .map(|(i, c)| (start + 1 + i, c));
    let mut out = String::new();
    while let Some((offset, ch)) = chars.next() {
        match ch {
            '"' => return Ok((out, offset + 1)),
            '\\' => {
                let bad_escape = || err(Kind::ReadError, offset, "invalid string escape");
                let escaped = match chars.next().map(|(_, c)| c) {
                    Some('"') => '"',
                    Some('\\') => '\\',
                    Some('n') => '\n',
                    Some('r') => '\r',
                    Some('t') => '\t',
                    Some('u') => {
                        if !matches!(chars.next(), Some((_, '{'))) {
                            return Err(bad_escape());
                        }
                        let mut digits = 0;
                        let mut scalar = 0;
                        loop {
                            match chars.next() {
                                Some((_, '}')) if digits > 0 => break,
                                Some((_, c)) if digits < 6 && c.is_ascii_hexdigit() => {
                                    scalar = scalar * 16 + c.to_digit(16).unwrap();
                                    digits += 1;
                                }
                                _ => return Err(bad_escape()),
                            }
                        }
                        char::from_u32(scalar).ok_or_else(bad_escape)?
                    }
                    _ => return Err(bad_escape()),
                };
                out.push(escaped);
            }
            c if c.is_control() => {
                return Err(err(
                    Kind::ReadError,
                    offset,
                    "unescaped control character in string",
                ))
            }
            c => out.push(c),
        }
    }
    Err(err(Kind::ReadError, start, "unclosed string literal"))
}

pub fn read(source: &str) -> Result<Vec<Tree>> {
    read_atoms(source, valid_atom)
}

/// Portable values carry explicit type tags. Their numeric payloads may
/// include unadorned positive I64 values and non-finite F64 values.
pub fn read_portable(source: &str) -> Result<Vec<Tree>> {
    read_atoms(source, |s| valid_atom(s) || s.parse::<f64>().is_ok())
}

fn read_atoms(source: &str, allowed: impl Fn(&str) -> bool) -> Result<Vec<Tree>> {
    let b = source.as_bytes();
    let mut roots = Vec::new();
    let mut stack: Vec<(usize, Vec<Tree>)> = Vec::new();
    let mut i = 0;
    while i < b.len() {
        let start = i;
        let tree = match b[i] {
            b' ' | b'\t' | b'\n' | b'\r' => {
                i += 1;
                continue;
            }
            b'"' => {
                let (text, end) = read_string(source, start)?;
                i = end;
                Tree {
                    start,
                    end,
                    node: Node::String(text),
                }
            }
            b';' => {
                while i < b.len() && b[i] != b'\n' {
                    if !b[i].is_ascii() {
                        return Err(err(Kind::ReadError, i, "non-ASCII outside string literal"));
                    }
                    i += 1
                }
                continue;
            }
            b'(' => {
                if stack.len() >= 256 {
                    return Err(err(Kind::Limit, i, "Limit(read): source nesting"));
                }
                stack.push((i, vec![]));
                i += 1;
                continue;
            }
            b')' => {
                i += 1;
                let (start, items) = stack
                    .pop()
                    .ok_or_else(|| err(Kind::ReadError, start, "unmatched closing parenthesis"))?;
                Tree {
                    start,
                    end: i,
                    node: Node::List(items),
                }
            }
            _ => {
                while i < b.len()
                    && !matches!(
                        b[i],
                        b' ' | b'\t' | b'\n' | b'\r' | b';' | b'(' | b')' | b'"'
                    )
                {
                    i += 1
                }
                if let Some(at) = b[start..i].iter().position(|c| !c.is_ascii()) {
                    return Err(err(
                        Kind::ReadError,
                        start + at,
                        "non-ASCII outside string literal",
                    ));
                }
                let s = &source[start..i];
                if !allowed(s) {
                    return Err(err(Kind::ReadError, start, format!("invalid token {s}")));
                }
                Tree {
                    start,
                    end: i,
                    node: Node::Atom(s.to_owned()),
                }
            }
        };
        match stack.last_mut() {
            Some((_, items)) => items.push(tree),
            None => roots.push(tree),
        }
    }
    if let Some((start, _)) = stack.last() {
        return Err(err(Kind::ReadError, *start, "unclosed list"));
    }
    Ok(roots)
}
