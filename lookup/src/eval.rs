//! Evaluate checked expressions. An affine local is consumed by taking its slot.
use crate::model::{validate_call, Datum, Expr, Program, Value};

type Eval<T> = Result<T, String>;
type Locals = Vec<Option<Value>>;

const CALL_DEPTH: usize = 128;

pub fn invoke(program: &Program, entry: usize, args: Vec<Value>) -> Eval<Value> {
    validate_call(program, entry, &args)?;
    call(program, entry, args, 0)
}

fn call(p: &Program, f: usize, args: Vec<Value>, depth: usize) -> Eval<Value> {
    if depth >= CALL_DEPTH {
        return Err("Limit(runtime): interpreter call stack".into());
    }
    let mut env = args.into_iter().map(Some).collect();
    eval(p, &p.funcs[f].body, &mut env, depth)
}

fn arm(p: &Program, expr: &Expr, env: &mut Locals, bindings: Vec<Value>, depth: usize) -> Eval<Value> {
    let start = env.len();
    env.extend(bindings.into_iter().map(Some));
    let result = eval(p, expr, env, depth);
    env.truncate(start);
    result
}

fn eval(p: &Program, expr: &Expr, env: &mut Locals, depth: usize) -> Eval<Value> {
    match expr {
        Expr::Word(n) => Ok(Value::Word(*n)),
        Expr::Bool(b) => Ok(Value::Bool(*b)),
        Expr::Sym(s) => Ok(Value::Symbol(s.clone())),
        Expr::Var(i) => {
            let slot = env.get_mut(*i).ok_or("InternalError: unknown local")?;
            if matches!(slot, Some(Value::Datum(_))) {
                return slot.take().ok_or_else(|| "InternalError: moved local".into());
            }
            slot.clone().ok_or_else(|| "InternalError: moved local".into())
        }
        Expr::Call(f, xs) => {
            let mut values = Vec::with_capacity(xs.len());
            for x in xs { values.push(eval(p, x, env, depth)?); }
            call(p, *f, values, depth + 1)
        }
        Expr::If(c, yes, no) => match eval(p, c, env, depth)? {
            Value::Bool(b) => eval(p, if b { yes } else { no }, env, depth),
            _ => Err("InternalError: expected boolean".into()),
        },
        Expr::SymEq(a, b) => {
            let a = eval(p, a, env, depth)?;
            let b = eval(p, b, env, depth)?;
            match (a, b) {
                (Value::Symbol(x), Value::Symbol(y)) => Ok(Value::Bool(x == y)),
                _ => Err("InternalError: expected symbols".into()),
            }
        }
        Expr::Make(t, k, value) => {
            let payload = match value {
                Some(e) => Some(Box::new(eval(p, e, env, depth)?)),
                None => None,
            };
            Ok(Value::Variant(*t, *k, payload))
        }
        Expr::Case(e, arms) => match eval(p, e, env, depth)? {
            Value::Variant(_, k, payload) => {
                let bindings = payload.into_iter().map(|boxed| *boxed).collect();
                arm(p, &arms[k], env, bindings, depth)
            }
            _ => Err("InternalError: expected variant".into()),
        },
        Expr::DatumCase(e, arms) => {
            let (k, bindings) = match eval(p, e, env, depth)? {
                Value::Datum(Datum::Nil) => (0, vec![]),
                Value::Datum(Datum::Bool(b)) => (1, vec![Value::Bool(b)]),
                Value::Datum(Datum::Num(n)) => (2, vec![Value::Word(n)]),
                Value::Datum(Datum::Sym(s)) => (3, vec![Value::Symbol(s)]),
                Value::Datum(Datum::Cons(h, t)) => (4, vec![Value::Datum(*h), Value::Datum(*t)]),
                _ => return Err("InternalError: expected datum".into()),
            };
            arm(p, &arms[k], env, bindings, depth)
        }
    }
}
