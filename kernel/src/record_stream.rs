//! Incremental record decoders shared with the standalone Rust backend.
use super::formats::{self, Json};
use std::io::{self, BufRead};

#[derive(Copy, Clone)]
pub enum Format {
    Csv,
    Array,
    Ndjson,
}

impl Format {
    pub fn operation(name: &str) -> Option<Self> {
        match name.strip_prefix("try-").unwrap_or(name) {
            "csv-each" => Some(Self::Csv),
            "json-array-each" => Some(Self::Array),
            "ndjson-each" => Some(Self::Ndjson),
            _ => None,
        }
    }
}

#[derive(PartialEq)]
enum ArrayPosition {
    Opening,
    ElementAfterComma,
    Closing,
}

pub struct Records {
    input: Box<dyn BufRead>,
    offset: u64,
    position: ArrayPosition,
    csv_after_cr: bool,
}

impl Records {
    pub fn new(input: Box<dyn BufRead>) -> Self {
        Self {
            input,
            offset: 0,
            position: ArrayPosition::Opening,
            csv_after_cr: false,
        }
    }

    fn invalid(&self, why: &str) -> io::Error {
        io::Error::new(
            io::ErrorKind::InvalidData,
            format!("at byte {}: {why}", self.offset),
        )
    }

    fn peek(&mut self) -> io::Result<Option<u8>> {
        Ok(self.input.fill_buf()?.first().copied())
    }

    fn pop(&mut self) -> io::Result<Option<u8>> {
        let first = self.peek()?;
        if first.is_some() {
            self.input.consume(1);
            self.offset += 1;
        }
        Ok(first)
    }

    pub fn csv(&mut self) -> io::Result<Option<Vec<String>>> {
        if self.csv_after_cr {
            self.csv_after_cr = false;
            if self.peek()? == Some(b'\n') {
                self.pop()?;
            }
        }
        match self.peek()? {
            None => return Ok(None),
            Some(b @ (b'\r' | b'\n')) => {
                self.pop()?;
                self.csv_after_cr = b == b'\r';
                return Ok(Some(Vec::new()));
            }
            _ => {}
        }
        let mut row = Vec::new();
        loop {
            let mut field = Vec::new();
            if self.peek()? == Some(b'"') {
                self.pop()?;
                loop {
                    match self.pop()? {
                        Some(b'"') if self.peek()? == Some(b'"') => {
                            self.pop()?;
                            field.push(b'"');
                        }
                        Some(b'"') => break,
                        Some(b) => field.push(b),
                        None => return Err(self.invalid("unterminated quoted CSV field")),
                    }
                }
            } else {
                while let Some(b) = self.peek()? {
                    match b {
                        b',' | b'\n' | b'\r' => break,
                        b'"' => return Err(self.invalid("quote in unquoted CSV field")),
                        _ => {
                            self.pop()?;
                            field.push(b);
                        }
                    }
                }
            }
            row.push(
                String::from_utf8(field).map_err(|_| self.invalid("invalid UTF-8 in CSV field"))?,
            );
            match self.pop()? {
                Some(b',') => {}
                Some(b @ (b'\r' | b'\n')) => {
                    self.csv_after_cr = b == b'\r';
                    break;
                }
                None => break,
                _ => return Err(self.invalid("expected delimiter after quoted CSV field")),
            }
        }
        Ok(Some(row))
    }

    fn json_space(&mut self) -> io::Result<()> {
        while matches!(self.peek()?, Some(b' ' | b'\t' | b'\r' | b'\n')) {
            self.pop()?;
        }
        Ok(())
    }

    fn json_value(start: u64, data: &[u8], depth: usize) -> io::Result<Json> {
        let text = std::str::from_utf8(data).map_err(|e| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                format!(
                    "at byte {}: invalid UTF-8 in JSON",
                    start + e.valid_up_to() as u64
                ),
            )
        })?;
        formats::parse_at_depth(text, depth).map_err(|reason| {
            io::Error::new(
                io::ErrorKind::InvalidData,
                format!("record starting at byte {start}: {reason}"),
            )
        })
    }

    pub fn ndjson(&mut self) -> io::Result<Option<Json>> {
        self.json_space()?;
        let start = self.offset;
        let mut line = Vec::new();
        let size = self.input.read_until(b'\n', &mut line)?;
        if size == 0 {
            return Ok(None);
        }
        self.offset += size as u64;
        Self::json_value(start, &line, 0).map(Some)
    }

    pub fn array(&mut self) -> io::Result<Option<Json>> {
        self.json_space()?;
        if self.position == ArrayPosition::Opening {
            if self.pop()? != Some(b'[') {
                return Err(self.invalid("expected a top-level JSON array"));
            }
            self.json_space()?;
            if self.peek()? == Some(b']') {
                self.pop()?;
                self.position = ArrayPosition::Closing;
            }
        }
        if self.position == ArrayPosition::Closing {
            self.json_space()?;
            return if self.peek()?.is_none() {
                Ok(None)
            } else {
                Err(self.invalid("trailing input after JSON array"))
            };
        }
        let start = self.offset;
        let mut element = Vec::new();
        let mut closing = Vec::new();
        let mut quoted = false;
        let mut escaped = false;
        loop {
            let Some(b) = self.pop()? else {
                return Err(self.invalid("unterminated JSON array"));
            };
            if quoted {
                if escaped {
                    escaped = false;
                } else if b == b'\\' {
                    escaped = true;
                } else if b == b'"' {
                    quoted = false;
                }
            } else {
                match b {
                    b',' | b']' if closing.is_empty() => {
                        self.position = if b == b',' {
                            ArrayPosition::ElementAfterComma
                        } else {
                            ArrayPosition::Closing
                        };
                        return Self::json_value(start, &element, 1).map(Some);
                    }
                    b' ' | b'\t' | b'\r' | b'\n' if closing.is_empty() => {
                        self.json_space()?;
                        if !matches!(self.peek()?, Some(b',' | b']')) {
                            return Err(
                                self.invalid("expected comma or closing bracket after JSON value")
                            );
                        }
                        continue;
                    }
                    b'"' => quoted = true,
                    b'[' | b'{' => {
                        // The outer array occupies the root nesting level.
                        if closing.len() == formats::MAX_JSON_DEPTH {
                            return Err(self.invalid("JSON nesting limit exceeded"));
                        }
                        closing.push(if b == b'[' { b']' } else { b'}' });
                    }
                    b']' | b'}' => {
                        if closing.pop() != Some(b) {
                            return Err(self.invalid("unmatched JSON delimiter"));
                        }
                    }
                    _ => {}
                }
            }
            element.push(b);
        }
    }
}

/// Reader errors are returned separately from errors raised inside a callback.
/// Dropping this frame closes the cursor on every return path.
#[allow(dead_code)] // Used by the standalone emitter; the CEK machine schedules each call itself.
pub fn visit<T, E>(
    file: io::Result<Box<dyn BufRead>>,
    next: fn(&mut Records) -> io::Result<Option<T>>,
    mut callback: impl FnMut(T) -> Result<bool, E>,
) -> Result<io::Result<()>, E> {
    let mut records = match file {
        Ok(file) => Records::new(file),
        Err(e) => return Ok(Err(e)),
    };
    loop {
        match next(&mut records) {
            Err(e) => return Ok(Err(e)),
            Ok(None) => return Ok(Ok(())),
            Ok(Some(value)) => {
                if !callback(value)? {
                    return Ok(Ok(()));
                }
            }
        }
    }
}
