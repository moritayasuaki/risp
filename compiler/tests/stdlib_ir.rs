//! Check that the Lean contracts quantify over the bodies shipped in stdlib/core.risp.
use risp_kernel::{prepare, Actual, Datum, Expr, ExprNode, Mode, Scrutinee, Type, Value};
use std::fmt::Write;

fn lean_expr(expr: &Expr) -> String {
    let app = |name: &str, inputs: &[Expr]| {
        format!(
            "(.{} {})",
            name,
            inputs.iter().map(lean_expr).collect::<Vec<_>>().join(" ")
        )
    };
    match &expr.node {
        ExprNode::Place(p, _) if p.fields.is_empty() => format!("(.var {})", p.root),
        ExprNode::Literal(Value::Bool(b)) => format!("(.boolean {})", b),
        ExprNode::Literal(Value::U32(n)) => format!("(.word {})", n),
        ExprNode::Literal(Value::Datum(Datum::Nil)) => ".nil".into(),
        ExprNode::Primitive(name, xs) => match name.as_str() {
            "cons" | "add" => app(name, xs),
            "symbol->datum" => app("symbolDatum", xs),
            _ => panic!("extend the Lean semantics for primitive {}", name),
        },
        ExprNode::Call(name, types, args) if types.is_empty() => match args.as_slice() {
            [Actual::Reborrow(id)] => format!("(.callShared {:?} {})", name, id),
            _ => panic!("extend the Lean semantics for the arguments to {}", name),
        },
        ExprNode::Match(Scrutinee::Shared(id), arms) => {
            let mut out = format!("(.matchRef {}", id);
            for arm in arms {
                for binder in &arm.binders {
                    write!(out, " {}", binder).unwrap();
                }
                write!(out, " {}", lean_expr(&arm.expr)).unwrap();
            }
            out.push(')');
            out
        }
        other => panic!(
            "extend the Lean semantics for checked expression {:?}",
            other
        ),
    }
}

#[test]
fn lean_bodies_come_from_the_checked_library() {
    let module = prepare(include_str!("../../stdlib/core.risp")).unwrap();
    let mut block = "def body : String → Option (Nat × Expr)\n".to_string();
    for (name, f) in module.functions() {
        let sig = &f.signature;
        let (mode, input, output) = match name.as_str() {
            "spine" => (Mode::Shared, Type::Datum, Type::U32),
            "is-cons" => (Mode::Shared, Type::Datum, Type::Bool),
            "singleton-symbol" => (Mode::Owned, Type::Symbol, Type::Datum),
            _ => panic!("unmodeled standard library function {}", name),
        };
        assert!(module.public_names().contains(name));
        assert!(sig.generics.is_empty());
        assert_eq!(sig.params.len(), 1);
        let p = &sig.params[0];
        assert_eq!((&p.mode, &p.ty, &sig.result), (&mode, &input, &output));
        writeln!(
            block,
            "  | {:?} => some ({}, {})",
            name,
            p.id,
            lean_expr(&f.body)
        )
        .unwrap();
    }
    block.push_str("  | _ => none\n");
    let lean = include_str!("../../stdlib/Stdlib.lean");
    let (_, region) = lean
        .split_once("-- BEGIN checked standard library\n")
        .unwrap();
    let (bodies, _) = region
        .split_once("-- END checked standard library")
        .unwrap();
    assert_eq!(
        bodies, block,
        "regenerate the changed bodies and recheck the contracts"
    );
}
