//! Primitive values and host operations shared by programs emitted by rispc.
//! This library has no dependency on a Risp reader, evaluator, or compiler.
#![forbid(unsafe_code)]

#[path = "../kernel/src/binary.rs"]
mod binary;
#[path = "../kernel/src/formats.rs"]
mod formats;

pub use binary::Checked;
pub use formats::*;

use std::collections::BTreeMap;
use std::fmt::Display;
use std::io::{self, Write};

pub type Map<T> = BTreeMap<String, T>;

#[derive(Clone, Default)]
pub struct Bytes(Vec<u8>);

fn checked_bytes((ok, (bytes, error)): Checked<Vec<u8>>) -> Checked<Bytes> {
    (ok, (Bytes(bytes), error))
}

pub fn bytes_from_hex(text: String) -> Checked<Bytes> {
    checked_bytes(binary::bytes_from_hex(text))
}
pub fn bytes_to_hex(bytes: Bytes) -> String {
    binary::bytes_to_hex(bytes.0)
}
pub fn bytes_from_utf8(text: String) -> Bytes {
    Bytes(binary::bytes_from_utf8(text))
}
pub fn bytes_to_utf8(bytes: Bytes) -> Checked<String> {
    binary::bytes_to_utf8(bytes.0)
}
pub fn bytes_from_list(values: Vec<u32>) -> Checked<Bytes> {
    checked_bytes(binary::bytes_from_list(values))
}
pub fn bytes_to_list(bytes: Bytes) -> Vec<u32> {
    binary::bytes_to_list(bytes.0)
}
pub fn bytes_concat(a: Bytes, b: Bytes) -> Bytes {
    Bytes(binary::bytes_concat(a.0, b.0))
}
pub fn bytes_len(bytes: &Bytes) -> i64 {
    binary::bytes_len(&bytes.0)
}
pub fn bytes_at(bytes: &Bytes, index: i64) -> Checked<u32> {
    binary::bytes_at(&bytes.0, index)
}
pub fn bytes_slice(bytes: &Bytes, start: i64, end: i64) -> Checked<Bytes> {
    checked_bytes(binary::bytes_slice(&bytes.0, start, end))
}

pub fn add(a: u32, b: u32) -> u32 {
    a.wrapping_add(b)
}
pub fn is_zero(n: u32) -> bool {
    n == 0
}

fn checked<T: Default>(v: Option<T>) -> (bool, T) {
    (v.is_some(), v.unwrap_or_default())
}

pub fn u32_to_i64(n: u32) -> i64 {
    i64::from(n)
}
pub fn i64_to_u32(n: i64) -> (bool, u32) {
    checked(n.try_into().ok())
}
pub fn parse_u32(s: String) -> (bool, u32) {
    checked(s.parse().ok())
}
pub fn format_u32(n: u32) -> String {
    n.to_string()
}
pub fn parse_i64(s: String) -> (bool, i64) {
    checked(s.parse().ok())
}
pub fn format_i64(n: i64) -> String {
    n.to_string()
}
pub fn i64_equal(a: i64, b: i64) -> bool {
    a == b
}
pub fn i64_lt(a: i64, b: i64) -> bool {
    a < b
}
pub fn i64_le(a: i64, b: i64) -> bool {
    a <= b
}
pub fn i64_gt(a: i64, b: i64) -> bool {
    a > b
}
pub fn i64_ge(a: i64, b: i64) -> bool {
    a >= b
}
pub fn i64_add(a: i64, b: i64) -> i64 {
    a.wrapping_add(b)
}
pub fn i64_sub(a: i64, b: i64) -> i64 {
    a.wrapping_sub(b)
}
pub fn i64_mul(a: i64, b: i64) -> i64 {
    a.wrapping_mul(b)
}
pub fn i64_neg(a: i64) -> i64 {
    a.wrapping_neg()
}
pub fn i64_checked_add(a: i64, b: i64) -> (bool, i64) {
    checked(a.checked_add(b))
}
pub fn i64_checked_sub(a: i64, b: i64) -> (bool, i64) {
    checked(a.checked_sub(b))
}
pub fn i64_checked_mul(a: i64, b: i64) -> (bool, i64) {
    checked(a.checked_mul(b))
}
pub fn i64_div(a: i64, b: i64) -> (bool, i64) {
    checked(a.checked_div(b))
}
pub fn i64_rem(a: i64, b: i64) -> (bool, i64) {
    checked(a.checked_rem(b))
}

pub fn string_equal(a: String, b: String) -> bool {
    a == b
}
pub fn string_contains(a: String, b: String) -> bool {
    a.contains(&b)
}
pub fn string_concat(mut a: String, b: String) -> String {
    a.push_str(&b);
    a
}
pub fn string_trim(a: String) -> String {
    a.trim().to_owned()
}
pub fn string_split(a: String, separator: String) -> Vec<String> {
    a.split(&separator).map(str::to_owned).collect()
}
pub fn string_join(parts: Vec<String>, separator: String) -> String {
    parts.join(&separator)
}

pub fn list_push<T>(mut xs: Vec<T>, item: T) -> Vec<T> {
    xs.push(item);
    xs
}
pub fn list_len<T>(xs: &[T]) -> u32 {
    xs.len() as u32
}
pub fn list_get_or<T: Clone>(xs: &[T], i: u32, default: T) -> T {
    xs.get(i as usize).cloned().unwrap_or(default)
}
pub fn map_put<T>(mut m: Map<T>, key: String, item: T) -> Map<T> {
    m.insert(key, item);
    m
}
pub fn map_len<T>(m: &Map<T>) -> u32 {
    m.len() as u32
}
pub fn map_get_or<T: Clone>(m: &Map<T>, key: String, default: T) -> T {
    m.get(&key).cloned().unwrap_or(default)
}
pub fn map_has<T>(m: &Map<T>, key: String) -> bool {
    m.contains_key(&key)
}
pub fn map_keys<T>(m: &Map<T>) -> Vec<String> {
    m.keys().cloned().collect()
}

pub fn from_checked<T>((ok, value): (bool, T), reason: String) -> Result<T, String> {
    if ok {
        Ok(value)
    } else {
        Err(reason)
    }
}
pub fn from_tagged<T>((ok, (value, reason)): Checked<T>) -> Result<T, String> {
    from_checked((ok, value), reason)
}

pub trait IntoResult<T> {
    fn into_result(self) -> Result<T, String>;
}

impl<T> IntoResult<T> for Checked<T> {
    fn into_result(self) -> Result<T, String> {
        from_tagged(self)
    }
}
impl<T> IntoResult<T> for Result<T, String> {
    fn into_result(self) -> Result<T, String> {
        self
    }
}
pub fn into_result<T>(value: impl IntoResult<T>) -> Result<T, String> {
    value.into_result()
}

fn tagged<T: Default>(value: io::Result<T>) -> Checked<T> {
    match value {
        Ok(v) => (true, (v, String::new())),
        Err(e) => (false, (T::default(), e.to_string())),
    }
}

pub fn fail(reason: impl Display) -> ! {
    let _ = writeln!(io::stderr().lock(), "{reason}");
    std::process::exit(1)
}

#[cfg(risp_restricted)]
#[path = "../kernel/src/diagnostic_wire.rs"]
mod diagnostic_wire;
#[cfg(risp_restricted)]
#[path = "restricted_io.rs"]
mod runtime_io;

#[cfg(not(risp_restricted))]
mod runtime_io {
    use super::*;
    use std::io::BufRead;

    fn host<T>(operation: &str, result: io::Result<T>) -> T {
        result.unwrap_or_else(|e| fail(format_args!("{operation}: {e}")))
    }
    fn line(mut stream: impl Write, text: &str) -> io::Result<()> {
        stream.write_all(text.as_bytes())?;
        stream.write_all(b"\n")?;
        stream.flush()
    }
    pub fn print(text: String) {
        host("print", line(io::stdout().lock(), &text));
    }
    pub fn eprint(text: String) {
        host("eprint", line(io::stderr().lock(), &text));
    }
    pub fn read_file(path: String) -> String {
        host("read-file", std::fs::read_to_string(path))
    }
    pub fn write_file(path: String, text: String) {
        host("write-file", std::fs::write(path, text));
    }
    pub fn try_read_file(path: String) -> Checked<String> {
        tagged(std::fs::read_to_string(path))
    }
    pub fn try_write_file(path: String, text: String) -> Checked<()> {
        tagged(std::fs::write(path, text))
    }

    fn input_line() -> io::Result<Option<String>> {
        let mut text = String::new();
        if io::stdin().lock().read_line(&mut text)? == 0 {
            return Ok(None);
        }
        if text.ends_with('\n') {
            text.pop();
            if text.ends_with('\r') {
                text.pop();
            }
        }
        Ok(Some(text))
    }
    pub fn next_line() -> (bool, String) {
        checked(host("next-line", input_line()))
    }
    pub fn read_line() -> String {
        host(
            "read-line",
            input_line().and_then(|line| {
                line.ok_or_else(|| io::Error::new(io::ErrorKind::UnexpectedEof, "end of input"))
            }),
        )
    }

    pub fn arguments() -> Vec<String> {
        raw_arguments()
    }
    pub(super) fn guest_error(message: String) -> ! {
        fail(message)
    }
    pub(super) fn report_denial() {}
}

pub use runtime_io::*;

fn raw_arguments() -> Vec<String> {
    std::env::args_os()
        .skip(1)
        .map(|v| {
            v.into_string()
                .unwrap_or_else(|_| fail("InterfaceError: arguments must be UTF-8"))
        })
        .collect()
}

pub trait ScriptExit {
    fn status(self) -> u8;
}
impl ScriptExit for () {
    fn status(self) -> u8 {
        0
    }
}
impl ScriptExit for u32 {
    fn status(self) -> u8 {
        self as u8
    }
}
impl<T: ScriptExit> ScriptExit for Result<T, String> {
    fn status(self) -> u8 {
        match self {
            Ok(v) => v.status(),
            Err(e) => runtime_io::guest_error(e),
        }
    }
}
pub fn finish(value: impl ScriptExit) -> ! {
    let status = value.status();
    runtime_io::report_denial();
    std::process::exit(i32::from(status))
}
