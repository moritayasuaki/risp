//! SQLite connection, statement and binding lifetimes for one atomic service request.
use crate::formats::{self, Data, Json};
use std::ffi::{c_char, c_int, c_void, CStr, CString};
use std::{ptr, slice};

type Handle = *mut c_void;
type Destructor = Option<unsafe extern "C" fn(Handle)>;
type Authorizer = Option<
    unsafe extern "C" fn(
        Handle,
        c_int,
        *const c_char,
        *const c_char,
        *const c_char,
        *const c_char,
    ) -> c_int,
>;
#[link(name = "sqlite3")]
extern "C" {
    fn sqlite3_open(path: *const c_char, db: *mut Handle) -> c_int;
    fn sqlite3_close(db: Handle) -> c_int;
    fn sqlite3_busy_timeout(db: Handle, ms: c_int) -> c_int;
    fn sqlite3_errcode(db: Handle) -> c_int;
    fn sqlite3_errmsg(db: Handle) -> *const c_char;
    fn sqlite3_exec(
        db: Handle,
        sql: *const c_char,
        cb: Option<
            unsafe extern "C" fn(Handle, c_int, *mut *mut c_char, *mut *mut c_char) -> c_int,
        >,
        context: Handle,
        error: *mut *mut c_char,
    ) -> c_int;
    fn sqlite3_set_authorizer(db: Handle, cb: Authorizer, context: Handle) -> c_int;
    fn sqlite3_prepare_v2(
        db: Handle,
        sql: *const c_char,
        n: c_int,
        stmt: *mut Handle,
        tail: *mut *const c_char,
    ) -> c_int;
    fn sqlite3_finalize(stmt: Handle) -> c_int;
    fn sqlite3_step(stmt: Handle) -> c_int;
    fn sqlite3_bind_parameter_count(stmt: Handle) -> c_int;
    fn sqlite3_bind_null(stmt: Handle, i: c_int) -> c_int;
    fn sqlite3_bind_int64(stmt: Handle, i: c_int, value: i64) -> c_int;
    fn sqlite3_bind_double(stmt: Handle, i: c_int, value: f64) -> c_int;
    fn sqlite3_bind_text(
        stmt: Handle,
        i: c_int,
        value: *const c_char,
        size: c_int,
        dtor: Destructor,
    ) -> c_int;
    fn sqlite3_bind_blob(
        stmt: Handle,
        i: c_int,
        value: *const c_void,
        size: c_int,
        dtor: Destructor,
    ) -> c_int;
    fn sqlite3_column_count(stmt: Handle) -> c_int;
    fn sqlite3_column_name(stmt: Handle, i: c_int) -> *const c_char;
    fn sqlite3_column_type(stmt: Handle, i: c_int) -> c_int;
    fn sqlite3_column_int64(stmt: Handle, i: c_int) -> i64;
    fn sqlite3_column_double(stmt: Handle, i: c_int) -> f64;
    fn sqlite3_column_text(stmt: Handle, i: c_int) -> *const u8;
    fn sqlite3_column_blob(stmt: Handle, i: c_int) -> *const c_void;
    fn sqlite3_column_bytes(stmt: Handle, i: c_int) -> c_int;
    fn sqlite3_total_changes64(db: Handle) -> i64;
    fn sqlite3_last_insert_rowid(db: Handle) -> i64;
}

type Result<T> = std::result::Result<T, String>;
struct Db(Handle);
impl Drop for Db {
    fn drop(&mut self) {
        unsafe {
            sqlite3_close(self.0);
        }
    }
}
struct Statement(Handle);
impl Drop for Statement {
    fn drop(&mut self) {
        unsafe {
            sqlite3_finalize(self.0);
        }
    }
}
fn text(p: *const c_char) -> Result<String> {
    if p.is_null() {
        return Err("SQLite allocation failed".into());
    }
    unsafe { CStr::from_ptr(p) }
        .to_str()
        .map(str::to_owned)
        .map_err(|_| "invalid UTF-8 from SQLite".into())
}
impl Db {
    fn open(path: &CStr) -> Result<Self> {
        let mut handle = ptr::null_mut();
        let rc = unsafe { sqlite3_open(path.as_ptr(), &mut handle) };
        if handle.is_null() {
            return Err("SQLite allocation failed".into());
        }
        let db = Self(handle);
        db.check(rc)?;
        Ok(db)
    }
    fn check(&self, code: c_int) -> Result<()> {
        if code == 0 {
            Ok(())
        } else {
            Err(text(unsafe { sqlite3_errmsg(self.0) })?)
        }
    }
    fn exec(&self, sql: &CStr) -> Result<()> {
        self.check(unsafe {
            sqlite3_exec(self.0, sql.as_ptr(), None, ptr::null_mut(), ptr::null_mut())
        })
    }
}

enum Binding {
    Null,
    Int(i64),
    Real(f64),
    Text(String),
    Blob(Vec<u8>),
}
fn decode_blob(s: &str) -> Result<Vec<u8>> {
    // Python bytes.fromhex accepts ASCII whitespace only between complete bytes.
    let error = |pos| format!("non-hexadecimal number found in fromhex() arg at position {pos}");
    if let Some(pos) = s.bytes().position(|b| !b.is_ascii()) {
        return Err(error(pos));
    }
    let mut input = s.bytes().enumerate();
    let mut out = Vec::new();
    while let Some((pos, high)) = input.next() {
        if matches!(high, b' ' | b'\t'..=b'\r') {
            continue;
        }
        let hi = char::from(high).to_digit(16).ok_or_else(|| error(pos))?;
        let (pos, low) = input.next().ok_or_else(|| error(s.len()))?;
        let lo = char::from(low).to_digit(16).ok_or_else(|| error(pos))?;
        out.push((hi * 16 + lo) as u8);
    }
    Ok(out)
}
fn bind(json: Json) -> Result<Binding> {
    match json.0 {
        Data::Null => Ok(Binding::Null),
        Data::Bool(b) => Ok(Binding::Int(i64::from(b))),
        Data::Text(s) => Ok(Binding::Text(s)),
        Data::Number(n) if !n.contains(['.', 'E', 'e']) => n
            .parse()
            .map(Binding::Int)
            .map_err(|_| "integer exceeds SQLite signed 64-bit range".into()),
        Data::Number(n) => n
            .parse::<f64>()
            .ok()
            .filter(|v| v.is_finite())
            .map(Binding::Real)
            .ok_or_else(|| "number exceeds finite SQLite REAL range".into()),
        Data::Object(mut obj) if obj.len() == 1 => match obj.remove("$blob") {
            Some(Json(Data::Text(s))) => Ok(Binding::Blob(decode_blob(&s)?)),
            _ => Err("expected a scalar SQLite parameter or a $blob hex object".into()),
        },
        _ => Err("expected a scalar SQLite parameter or a $blob hex object".into()),
    }
}
fn number(n: impl ToString) -> Json {
    Json(Data::Number(n.to_string()))
}
/// Python's JSON encoder uses the nearest shortest round-trip decimal, breaking
/// ties toward an even digit. Rust's shortest rendering can choose the other
/// midpoint (e.g. 1000000000000000.25). Re-round to that shortest precision,
/// retaining the original if the nearest decimal lies outside the round-trip interval.
fn real_number(value: f64) -> Result<Json> {
    if !value.is_finite() {
        return Err("non-finite SQLite REAL result".into());
    }
    if value == 0.0 {
        return Ok(Json(Data::Number(
            if value.is_sign_negative() {
                "-0.0"
            } else {
                "0.0"
            }
            .into(),
        )));
    }
    let magnitude = value.abs();
    let shortest = format!("{magnitude:e}");
    let (mantissa, _) = shortest.split_once('e').expect("scientific notation");
    let precision = mantissa
        .split_once('.')
        .map_or(0, |(_, fraction)| fraction.len());
    let rounded = format!("{magnitude:.precision$e}");
    let decimal = if rounded == shortest || rounded.parse::<f64>() == Ok(magnitude) {
        rounded
    } else {
        shortest
    };
    let (mantissa, power) = decimal.split_once('e').expect("scientific notation");
    let power: i32 = power.parse().expect("binary64 decimal exponent");
    let mut out = if value.is_sign_negative() {
        String::from("-")
    } else {
        String::new()
    };
    if !(-4..16).contains(&power) {
        use std::fmt::Write;
        write!(out, "{mantissa}e{power:+03}").unwrap();
    } else {
        let digits = mantissa.replace('.', "");
        let point = power + 1;
        if point <= 0 {
            out.push_str("0.");
            out.push_str(&"0".repeat((-point) as usize));
            out.push_str(&digits);
        } else if point as usize >= digits.len() {
            out.push_str(&digits);
            out.push_str(&"0".repeat(point as usize - digits.len()));
            out.push_str(".0");
        } else {
            let (whole, fraction) = digits.split_at(point as usize);
            out.push_str(whole);
            out.push('.');
            out.push_str(fraction);
        }
    }
    Ok(Json(Data::Number(out)))
}

fn column(db: &Db, stmt: &Statement, i: c_int) -> Result<Json> {
    // SQLite owns the returned memory through the next step/finalize. Copy it before either.
    unsafe {
        Ok(match sqlite3_column_type(stmt.0, i) {
            1 => number(sqlite3_column_int64(stmt.0, i)),
            2 => real_number(sqlite3_column_double(stmt.0, i))?,
            kind @ (3 | 4) => {
                let p = if kind == 3 {
                    sqlite3_column_text(stmt.0, i)
                } else {
                    sqlite3_column_blob(stmt.0, i).cast::<u8>()
                };
                // A failed conversion has the same null/zero return as empty
                // data. Check sqlite3_errcode before any other SQLite call.
                const SQLITE_NOMEM: c_int = 7;
                if p.is_null() {
                    if sqlite3_errcode(db.0) == SQLITE_NOMEM {
                        return Err("SQLite column allocation failed".into());
                    }
                    if kind == 3 {
                        return Err("SQLite returned NULL for a TEXT column".into());
                    }
                    return Ok(formats::json_object(
                        [("$blob".into(), formats::json_string(String::new()))].into(),
                    ));
                }
                let n = sqlite3_column_bytes(stmt.0, i) as usize;
                if n == 0 && sqlite3_errcode(db.0) == SQLITE_NOMEM {
                    return Err("SQLite column allocation failed".into());
                }
                let bytes = if n == 0 {
                    &[][..]
                } else {
                    slice::from_raw_parts(p, n)
                };
                if kind == 3 {
                    formats::json_string(
                        std::str::from_utf8(bytes)
                            .map_err(|_| "invalid UTF-8 in SQLite TEXT")?
                            .into(),
                    )
                } else {
                    use std::fmt::Write;
                    let mut hex = String::with_capacity(n.saturating_mul(2));
                    for b in bytes {
                        write!(hex, "{b:02x}").unwrap();
                    }
                    formats::json_object([("$blob".into(), formats::json_string(hex))].into())
                }
            }
            _ => formats::json_null(),
        })
    }
}

fn statement(db: &Db, sql: &str, params: Vec<Json>, query: bool) -> Result<Json> {
    let sql = CString::new(sql).map_err(|_| "NUL in SQL statement")?;
    // Bindings are declared before the statement and outlive its finalization (SQLITE_STATIC).
    let bindings = params.into_iter().map(bind).collect::<Result<Vec<_>>>()?;
    let mut raw = ptr::null_mut();
    let mut tail = ptr::null();
    let rc = unsafe { sqlite3_prepare_v2(db.0, sql.as_ptr(), -1, &mut raw, &mut tail) };
    let stmt = Statement(raw);
    db.check(rc)?;
    if stmt.0.is_null() {
        // sqlite3_prepare_v2 returns no statement for an empty/comment-only
        // string. Python's execute reports an empty change and null lastrowid.
        if !bindings.is_empty() {
            return Err("incorrect number of SQLite parameters".into());
        }
        if query {
            return Err("query did not return columns".into());
        }
        return Ok(formats::json_object(
            [
                ("changes".into(), number(0)),
                ("lastrowid".into(), formats::json_null()),
            ]
            .into(),
        ));
    }
    // Let SQLite identify comments and whitespace in the tail. Reject a second statement.
    let mut extra = ptr::null_mut();
    let rc = unsafe { sqlite3_prepare_v2(db.0, tail, -1, &mut extra, ptr::null_mut()) };
    let extra = Statement(extra);
    db.check(rc)?;
    if !extra.0.is_null() {
        return Err("expected one SQL statement".into());
    }
    if bindings.len() != unsafe { sqlite3_bind_parameter_count(stmt.0) } as usize {
        return Err("incorrect number of SQLite parameters".into());
    }
    for (n, value) in bindings.iter().enumerate() {
        let i = (n + 1) as c_int;
        let size = |len| c_int::try_from(len).map_err(|_| "SQLite value too large");
        db.check(unsafe {
            match value {
                Binding::Null => sqlite3_bind_null(stmt.0, i),
                Binding::Int(v) => sqlite3_bind_int64(stmt.0, i, *v),
                Binding::Real(v) => sqlite3_bind_double(stmt.0, i, *v),
                Binding::Text(v) => {
                    sqlite3_bind_text(stmt.0, i, v.as_ptr().cast(), size(v.len())?, None)
                }
                Binding::Blob(v) => {
                    sqlite3_bind_blob(stmt.0, i, v.as_ptr().cast(), size(v.len())?, None)
                }
            }
        })?;
    }
    collect_result(db, &stmt, query)
}

fn step(db: &Db, stmt: &Statement) -> Result<bool> {
    match unsafe { sqlite3_step(stmt.0) } {
        100 => Ok(true),  // SQLITE_ROW
        101 => Ok(false), // SQLITE_DONE
        _ => Err(text(unsafe { sqlite3_errmsg(db.0) })?),
    }
}

fn collect_result(db: &Db, stmt: &Statement, query: bool) -> Result<Json> {
    let before = unsafe { sqlite3_total_changes64(db.0) };
    // sqlite3_prepare_v2 automatically recompiles on the first step if another
    // connection changed the schema. Read names/count from the executed statement.
    let mut has_row = step(db, stmt)?;
    let cols = unsafe { sqlite3_column_count(stmt.0) };
    if query != (cols != 0) {
        return Err(if query {
            "query did not return columns"
        } else {
            "use sqlite-query for statements returning rows"
        }
        .into());
    }
    let columns = (0..cols)
        .map(|i| text(unsafe { sqlite3_column_name(stmt.0, i) }).map(formats::json_string))
        .collect::<Result<Vec<_>>>()?;
    let mut rows = Vec::new();
    while has_row {
        rows.push(formats::json_array(
            (0..cols)
                .map(|i| column(db, stmt, i))
                .collect::<Result<Vec<_>>>()?,
        ));
        has_row = step(db, stmt)?;
    }
    Ok(formats::json_object(if query {
        [
            ("columns".into(), formats::json_array(columns)),
            ("rows".into(), formats::json_array(rows)),
        ]
        .into()
    } else {
        [
            (
                "changes".into(),
                number(unsafe { sqlite3_total_changes64(db.0) } - before),
            ),
            (
                "lastrowid".into(),
                number(unsafe { sqlite3_last_insert_rowid(db.0) }),
            ),
        ]
        .into()
    }))
}

unsafe extern "C" fn authorize(
    _: Handle,
    action: c_int,
    _: *const c_char,
    _: *const c_char,
    _: *const c_char,
    _: *const c_char,
) -> c_int {
    // SQLITE_TRANSACTION, ATTACH, DETACH, SAVEPOINT. The adapter owns BEGIN/COMMIT.
    i32::from(matches!(action, 22 | 24 | 25 | 32))
}
pub fn execute(path: &str, mode: &str, sql: &str, payload: &str) -> Result<String> {
    if path.is_empty() || !matches!(mode, "query" | "execute" | "transaction") {
        return Err("invalid SQLite request".into());
    }
    let Json(Data::Array(values)) = formats::parse(payload)? else {
        return Err("expected SQLite parameter array".into());
    };
    let path = CString::new(path).map_err(|_| "NUL in SQLite path")?;
    let db = Db::open(&path)?;
    db.check(unsafe { sqlite3_busy_timeout(db.0, 5000) })?;
    db.exec(c"BEGIN")?;
    db.check(unsafe { sqlite3_set_authorizer(db.0, Some(authorize), ptr::null_mut()) })?;
    let result = if mode == "transaction" {
        let mut out = Vec::new();
        for item in values {
            let Json(Data::Object(mut obj)) = item else {
                return Err("invalid SQLite transaction item".into());
            };
            let Some(Json(Data::Text(stmt))) = obj.remove("sql") else {
                return Err("transaction item needs a sql string".into());
            };
            let args = match obj.remove("params") {
                None => Vec::new(),
                Some(Json(Data::Array(xs))) => xs,
                _ => return Err("transaction item needs a params array".into()),
            };
            out.push(statement(&db, &stmt, args, false)?);
        }
        formats::json_array(out)
    } else {
        statement(&db, sql, values, mode == "query")?
    };
    let result = result.encode();
    db.check(unsafe { sqlite3_set_authorizer(db.0, None, ptr::null_mut()) })?;
    db.exec(c"COMMIT")?;
    Ok(result)
}

#[cfg(test)]
#[path = "sqlite_tests.rs"]
mod tests;
