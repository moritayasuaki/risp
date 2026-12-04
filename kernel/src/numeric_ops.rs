//! Signatures and dynamic value conversions of the scripting scalar operations.
use crate::{numbers, Type, Value};

trait Scalar: Sized {
    fn ty() -> Type;
    fn encode(self) -> Value;
    fn decode(v: Value) -> Option<Self>;
}
macro_rules! scalar {
    ($t:ty, $variant:ident) => {
        impl Scalar for $t {
            fn ty() -> Type {
                Type::$variant
            }
            fn encode(self) -> Value {
                Value::$variant(self)
            }
            fn decode(v: Value) -> Option<Self> {
                match v {
                    Value::$variant(n) => Some(n),
                    _ => None,
                }
            }
        }
    };
}
scalar!(i64, I64);
scalar!(u32, U32);
scalar!(bool, Bool);
scalar!(String, String);
scalar!(numbers::Date, Date);

impl Scalar for f64 {
    fn ty() -> Type {
        Type::F64
    }
    fn encode(self) -> Value {
        Value::F64(numbers::Float::new(self))
    }
    fn decode(v: Value) -> Option<Self> {
        match v {
            Value::F64(n) => Some(n.value()),
            _ => None,
        }
    }
}
impl<T: Scalar> Scalar for (bool, T) {
    fn ty() -> Type {
        Type::Pair(Box::new(Type::Bool), Box::new(T::ty()))
    }
    fn encode(self) -> Value {
        Value::Pair(Box::new(Value::Bool(self.0)), Box::new(self.1.encode()))
    }
    fn decode(v: Value) -> Option<Self> {
        let Value::Pair(a, b) = v else {
            return None;
        };
        Some((bool::decode(*a)?, T::decode(*b)?))
    }
}

trait Unary<A, R> {
    fn signature(self) -> (Vec<Type>, Type);
    fn eval(self, args: &mut std::vec::IntoIter<Value>) -> Option<Value>;
}
impl<A: Scalar, R: Scalar, F: FnOnce(A) -> R> Unary<A, R> for F {
    fn signature(self) -> (Vec<Type>, Type) {
        (vec![A::ty()], R::ty())
    }
    fn eval(self, args: &mut std::vec::IntoIter<Value>) -> Option<Value> {
        Some(self(A::decode(args.next()?)?).encode())
    }
}
trait Binary<A, B, R> {
    fn signature(self) -> (Vec<Type>, Type);
    fn eval(self, args: &mut std::vec::IntoIter<Value>) -> Option<Value>;
}
impl<A: Scalar, B: Scalar, R: Scalar, F: FnOnce(A, B) -> R> Binary<A, B, R> for F {
    fn signature(self) -> (Vec<Type>, Type) {
        (vec![A::ty(), B::ty()], R::ty())
    }
    fn eval(self, args: &mut std::vec::IntoIter<Value>) -> Option<Value> {
        Some(self(A::decode(args.next()?)?, B::decode(args.next()?)?).encode())
    }
}

// The Rust function signature defines both the Risp type and argument marshalling.
macro_rules! operations {
    ($($name:literal => $f:ident),* $(,)?) => {
        pub(crate) fn signature(name: &str) -> Option<(Vec<Type>,Type)> {
            Some(match name { $($name => numbers::$f.signature(),)* _ => return None })
        }
        pub(crate) fn evaluate(name: &str, args: Vec<Value>) -> Option<Value> {
            let mut args = args.into_iter();
            match name { $($name => numbers::$f.eval(&mut args),)* _ => None }
        }
        pub fn is_numeric_op(name: &str) -> bool { matches!(name, $($name)|*) }
    }
}
operations! {
    "parse-i64" => parse_i64, "format-i64" => format_i64, "i64-neg" => i64_neg,
    "i64-add" => i64_add, "i64-sub" => i64_sub, "i64-mul" => i64_mul,
    "i64-checked-add" => i64_checked_add, "i64-checked-sub" => i64_checked_sub, "i64-checked-mul" => i64_checked_mul,
    "i64-div" => i64_div, "i64-rem" => i64_rem,
    "i64-equal" => i64_equal, "i64-lt" => i64_lt, "i64-le" => i64_le, "i64-gt" => i64_gt, "i64-ge" => i64_ge,
    "parse-f64" => parse_f64, "format-f64" => format_f64, "f64-neg" => f64_neg,
    "f64-add" => f64_add, "f64-sub" => f64_sub, "f64-mul" => f64_mul, "f64-div" => f64_div,
    "f64-is-finite" => f64_is_finite, "f64-is-nan" => f64_is_nan,
    "f64-equal" => f64_equal, "f64-lt" => f64_lt, "f64-le" => f64_le, "f64-gt" => f64_gt, "f64-ge" => f64_ge,
    "i64-to-f64" => i64_to_f64, "f64-to-i64" => f64_to_i64, "i64-to-u32" => i64_to_u32, "u32-to-i64" => u32_to_i64,
    "date-parse" => date_parse, "date-format" => date_format, "date-add-days" => date_add_days, "date-days-between" => date_days_between,
    "date-year" => date_year, "date-month" => date_month, "date-day" => date_day, "date-weekday" => date_weekday,
    "date-equal" => date_equal, "date-lt" => date_lt, "date-le" => date_le, "date-gt" => date_gt, "date-ge" => date_ge,
}

pub fn literal(s: &str) -> Option<(Type, Value)> {
    if let Some(n) = numbers::signed_literal(s) {
        return Some((Type::I64, Value::I64(n)));
    }
    numbers::float_literal(s).map(|n| (Type::F64, n.encode()))
}
