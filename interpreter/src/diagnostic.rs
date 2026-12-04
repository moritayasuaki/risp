//! Attach a source excerpt without changing the diagnostic class or its byte offset.
use crate::Error;
use std::fmt::Write;

pub(crate) fn annotate(mut error: Error, label: &str, source: &str) -> Error {
    let mut at = error.offset.min(source.len());
    while !source.is_char_boundary(at) {
        at -= 1;
    }
    let before = &source[..at];
    let start = before.rfind('\n').map_or(0, |pos| pos + 1);
    let line = before.bytes().filter(|b| *b == b'\n').count() + 1;
    let prefix = &source[start..at];
    let column = prefix.chars().count() + 1;
    let original = source[start..]
        .split('\n')
        .next()
        .unwrap_or("")
        .trim_end_matches('\r');
    let gutter = line.to_string().len();
    let mut indent = String::new();
    let mut excerpt = String::new();
    for (i, ch) in original.char_indices() {
        if ch == '\t' {
            excerpt.push(ch);
            if i < prefix.len() {
                indent.push(ch);
            }
        } else if ch.is_control() {
            let spelling = ch.escape_default().to_string();
            if i < prefix.len() {
                indent.push_str(&" ".repeat(spelling.len()));
            }
            excerpt.push_str(&spelling);
        } else {
            excerpt.push(ch);
            if i < prefix.len() {
                indent.push(' ');
            }
        }
    }
    write!(
        error.message,
        "\n  --> {label}:{line}:{column}\n{line} | {excerpt}\n{:gutter$} | {indent}^",
        ""
    )
    .unwrap();
    error
}
