//! Checked collection transformations. The last operand is the callback.
use crate::{Type, Value};
use std::cmp::Ordering;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ListOp {
    Map,
    Filter,
    Fold,
    Sort,
    SortBy,
}

impl ListOp {
    pub fn from_name(name: &str) -> Option<Self> {
        Some(match name {
            "list-map" => Self::Map,
            "list-filter" => Self::Filter,
            "list-fold" => Self::Fold,
            "list-sort" => Self::Sort,
            "list-sort-by" => Self::SortBy,
            _ => return None,
        })
    }

    pub fn arity(self) -> usize {
        match self {
            Self::Fold => 3,
            Self::Sort => 1,
            _ => 2,
        }
    }

    pub fn has_callback(self) -> bool {
        self != Self::Sort
    }

    pub(crate) fn result_type(self, args: &[Type]) -> Option<Type> {
        use Type::{Fn, List};
        match (self, args) {
            (Self::Map, [List(t), Fn(params, out)])
                if params.as_slice() == std::slice::from_ref(t.as_ref()) =>
            {
                Some(List(out.clone()))
            }
            (Self::Filter, [List(t), Fn(params, out)])
                if params.as_slice() == std::slice::from_ref(t.as_ref()) && **out == Type::Bool =>
            {
                Some(List(t.clone()))
            }
            (Self::Fold, [List(t), acc, Fn(params, out)])
                if matches!(params.as_slice(), [a, b] if a == acc && b == t.as_ref())
                    && out.as_ref() == acc =>
            {
                Some(acc.clone())
            }
            (Self::SortBy, [List(t), Fn(params, key)])
                if params.as_slice() == std::slice::from_ref(t.as_ref()) && ordered(key) =>
            {
                Some(List(t.clone()))
            }
            (Self::Sort, [List(t)]) if ordered(t) => Some(List(t.clone())),
            _ => None,
        }
    }
}

fn ordered(t: &Type) -> bool {
    matches!(
        t,
        Type::Bool | Type::U32 | Type::I64 | Type::F64 | Type::String | Type::Symbol | Type::Date
    )
}

/// Both the expression checker and typed invocation check keys before reaching sort.
pub(crate) fn compare(a: &Value, b: &Value) -> Ordering {
    match (a, b) {
        (Value::Bool(a), Value::Bool(b)) => a.cmp(b),
        (Value::U32(a), Value::U32(b)) => a.cmp(b),
        (Value::I64(a), Value::I64(b)) => a.cmp(b),
        (Value::F64(a), Value::F64(b)) => a.value().total_cmp(&b.value()),
        (Value::String(a), Value::String(b)) | (Value::Symbol(a), Value::Symbol(b)) => a.cmp(b),
        (Value::Date(a), Value::Date(b)) => a.cmp(b),
        _ => unreachable!("sort requires homogeneous checked scalar keys"),
    }
}
