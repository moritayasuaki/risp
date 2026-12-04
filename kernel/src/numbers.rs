//! Deterministic scalar operations shared by Risp and emitted Rust programs.
use std::fmt;

/// Portable floating values have one NaN representation and retain signed zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Default)]
pub struct Float(u64);

impl Float {
    pub fn new(x: f64) -> Self {
        Self(if x.is_nan() {
            f64::NAN.to_bits()
        } else {
            x.to_bits()
        })
    }
    pub fn value(self) -> f64 {
        f64::from_bits(self.0)
    }
}

/// Distinguish extended numeric literals from U32 words and identifiers.
pub fn signed_literal(s: &str) -> Option<i64> {
    let number = if let Some(n) = s.strip_suffix("i64") {
        n
    } else if s.starts_with(['+', '-']) {
        s
    } else {
        return None;
    };
    number.parse().ok()
}

pub fn float_literal(s: &str) -> Option<f64> {
    let (number, explicit) = match s.strip_suffix("f64") {
        Some(n) => (n, true),
        None => (s, false),
    };
    if !explicit && !number.contains(['.', 'e', 'E']) {
        return None;
    }
    if !number.bytes().any(|b| b.is_ascii_digit()) {
        return None;
    }
    number.parse::<f64>().ok().filter(|v| v.is_finite())
}

fn checked<T: Default>(v: Option<T>) -> (bool, T) {
    (v.is_some(), v.unwrap_or_default())
}

pub fn parse_i64(s: String) -> (bool, i64) {
    checked(s.parse().ok())
}
pub fn format_i64(n: i64) -> String {
    n.to_string()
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
pub fn i64_neg(a: i64) -> i64 {
    a.wrapping_neg()
}

pub fn parse_f64(s: String) -> (bool, f64) {
    checked(s.parse().ok())
}
pub fn format_f64(x: f64) -> String {
    x.to_string()
}
pub fn f64_add(a: f64, b: f64) -> f64 {
    a + b
}
pub fn f64_sub(a: f64, b: f64) -> f64 {
    a - b
}
pub fn f64_mul(a: f64, b: f64) -> f64 {
    a * b
}
pub fn f64_div(a: f64, b: f64) -> f64 {
    a / b
}
pub fn f64_neg(a: f64) -> f64 {
    -a
}
pub fn f64_is_finite(a: f64) -> bool {
    a.is_finite()
}
pub fn f64_is_nan(a: f64) -> bool {
    a.is_nan()
}
pub fn i64_to_f64(a: i64) -> f64 {
    a as f64
}
pub fn f64_to_i64(x: f64) -> (bool, i64) {
    // i64::MAX rounds up to +2^63 as f64, so the upper bound is exclusive.
    checked(((-9223372036854775808.0..9223372036854775808.0).contains(&x)).then_some(x as i64))
}
pub fn i64_to_u32(n: i64) -> (bool, u32) {
    checked(n.try_into().ok())
}
pub fn u32_to_i64(n: u32) -> i64 {
    i64::from(n)
}

macro_rules! comparisons {
    ($ty:ty, $eq:ident, $lt:ident, $le:ident, $gt:ident, $ge:ident) => {
        pub fn $eq(a: $ty, b: $ty) -> bool {
            a == b
        }
        pub fn $lt(a: $ty, b: $ty) -> bool {
            a < b
        }
        pub fn $le(a: $ty, b: $ty) -> bool {
            a <= b
        }
        pub fn $gt(a: $ty, b: $ty) -> bool {
            a > b
        }
        pub fn $ge(a: $ty, b: $ty) -> bool {
            a >= b
        }
    };
}
comparisons!(i64, i64_equal, i64_lt, i64_le, i64_gt, i64_ge);
comparisons!(f64, f64_equal, f64_lt, f64_le, f64_gt, f64_ge);
comparisons!(Date, date_equal, date_lt, date_le, date_gt, date_ge);

/// Zero-based days since 0001-01-01 in the proleptic Gregorian calendar.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct Date(i32);

fn before_year(y: i32) -> i32 {
    let n = y - 1;
    n * 365 + n / 4 - n / 100 + n / 400
}
fn month_length(y: i32, m: i32) -> i32 {
    match m {
        2 if y % 4 == 0 && (y % 100 != 0 || y % 400 == 0) => 29,
        2 => 28,
        4 | 6 | 9 | 11 => 30,
        _ => 31,
    }
}
impl Date {
    pub fn from_parts(y: i32, m: i32, d: i32) -> Option<Self> {
        if !(1..=9999).contains(&y)
            || !(1..=12).contains(&m)
            || !(1..=month_length(y, m)).contains(&d)
        {
            return None;
        }
        let offset: i32 = (1..m).map(|i| month_length(y, i)).sum();
        Some(Self(before_year(y) + offset + d - 1))
    }
    pub fn parse(s: &str) -> Option<Self> {
        let bytes = s.as_bytes();
        if bytes.len() != 10
            || !bytes.iter().enumerate().all(|(i, b)| {
                if i == 4 || i == 7 {
                    *b == b'-'
                } else {
                    b.is_ascii_digit()
                }
            })
        {
            return None;
        }
        Self::from_parts(
            s[..4].parse().ok()?,
            s[5..7].parse().ok()?,
            s[8..].parse().ok()?,
        )
    }
    fn parts(self) -> (i32, i32, i32) {
        let (mut y, mut end) = (1, 10000);
        while end - y > 1 {
            let middle = (y + end) / 2;
            if before_year(middle) <= self.0 {
                y = middle;
            } else {
                end = middle;
            }
        }
        let mut offset = self.0 - before_year(y);
        let mut m = 1;
        while offset >= month_length(y, m) {
            offset -= month_length(y, m);
            m += 1;
        }
        (y, m, offset + 1)
    }
}
impl fmt::Display for Date {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let (year, month, day) = self.parts();
        write!(f, "{year:04}-{month:02}-{day:02}")
    }
}
pub fn date_parse(s: String) -> (bool, Date) {
    checked(Date::parse(&s))
}
pub fn date_format(d: Date) -> String {
    d.to_string()
}
pub fn date_add_days(d: Date, n: i64) -> (bool, Date) {
    let offset = i64::from(d.0)
        .checked_add(n)
        .filter(|v| (0..i64::from(before_year(10000))).contains(v));
    checked(offset.map(|v| Date(v as i32)))
}
pub fn date_days_between(start: Date, end: Date) -> i64 {
    i64::from(end.0 - start.0)
}
pub fn date_year(d: Date) -> i64 {
    i64::from(d.parts().0)
}
pub fn date_month(d: Date) -> i64 {
    i64::from(d.parts().1)
}
pub fn date_day(d: Date) -> i64 {
    i64::from(d.parts().2)
}
pub fn date_weekday(d: Date) -> i64 {
    i64::from(d.0 % 7 + 1)
}
