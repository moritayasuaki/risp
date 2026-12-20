//! Emit a continuation ownership certificate from resolved executable IR.
//! The independent Lean checker receives names, binder identities, branch
//! structure and every operand of every statement. It inspects the code
//! without relying on the Rust type checker's tally of legal transfers.
use crate::{Actual, Expr, ExprNode, Mode, Ready, Scrutinee, Stmt, Type};
use std::fmt::Write;

fn bundle(values: impl IntoIterator<Item = String>) -> String {
    fn write_bundle(items: &[String], into: &mut String) {
        match items {
            [] => into.push_str(".atom"),
            [one] => into.push_str(one),
            _ => {
                let (left, right) = items.split_at(items.len() / 2);
                into.push_str("(.bundle ");
                write_bundle(left, into);
                into.push(' ');
                write_bundle(right, into);
                into.push(')');
            }
        }
    }
    // Keep wide argument lists and blocks within the Lean parser's depth.
    let items: Vec<_> = values.into_iter().filter(|s| s != ".atom").collect();
    let mut result = String::new();
    write_bundle(&items, &mut result);
    result
}

fn access(id: usize) -> String {
    format!("(.access {id})")
}

fn actual(arg: &Actual) -> String {
    match arg {
        Actual::Owned(e) => expr(e),
        Actual::Reborrow(id) => access(*id),
        Actual::Share(p) => access(p.root),
    }
}

fn stmt(s: &Stmt) -> String {
    match s {
        Stmt::BindOk(_, e) | Stmt::Bind(_, _, _, e) | Stmt::Drop(e) => expr(e),
        Stmt::Borrow { input, .. } => access(input.root),
        Stmt::Assign(p, e) | Stmt::Replace(p, e) => bundle([access(p.root), expr(e)]),
        Stmt::Write(id, e) => bundle([access(*id), expr(e)]),
        Stmt::Touch(id) => access(*id),
    }
}

fn expr(e: &Expr) -> String {
    match &e.node {
        ExprNode::Literal(_) => ".atom".into(),
        ExprNode::Place(p, false) if p.fields.is_empty() => format!("(.move {})", p.root),
        ExprNode::Place(p, _) => access(p.root),
        ExprNode::Load(id) => access(*id),
        // Include the pure capture set in the neutral part of the linear
        // obligation. The action body has its own declaration in the image.
        ExprNode::Primitive(op, args) if op == "@after" => {
            format!("(.block false {} {})", expr(&args[1]), expr(&args[0]))
        }
        ExprNode::Primitive(_, args) => {
            format!("(.bundle .atom {})", bundle(args.iter().map(expr)))
        }
        ExprNode::If(test, yes, no) => {
            format!("(.branch {} {} {})", expr(test), expr(yes), expr(no))
        }
        ExprNode::Match(s, arms) => {
            let inspect = match s {
                Scrutinee::Shared(id) => access(*id),
                Scrutinee::Owned(e) | Scrutinee::Outcome(e) => expr(e),
            };
            let choices = arms
                .iter()
                .rev()
                .map(|arm| expr(&arm.expr))
                .reduce(|right, left| format!("(.branch .atom {left} {right})"))
                .expect("checked match has arms");
            format!("(.block false {inspect} {choices})")
        }
        ExprNode::ForEach(_, items, body) => {
            // Even a single-body loop is an ordinary expression, never a tail leaf.
            format!("(.bundle {} {})", expr(items), expr(body))
        }
        ExprNode::Block(stmts, tail) => {
            let early = stmts.iter().any(|s| matches!(s, Stmt::BindOk(..)));
            format!(
                "(.block {early} {} {})",
                bundle(stmts.iter().map(stmt)),
                expr(tail)
            )
        }
        ExprNode::Function(n, _) => {
            let tag = if e.ty.takes_continuation() {
                "handler"
            } else {
                "pointer"
            };
            format!("(.{tag} {n:?} .atom)")
        }
        ExprNode::Closure(n, caps) => {
            let tag = if matches!(e.ty, Type::Cont(..)) {
                "fresh"
            } else if e.ty.takes_continuation() {
                "handler"
            } else {
                "pointer"
            };
            format!("(.{tag} {n:?} {})", bundle(caps.iter().map(expr)))
        }
        ExprNode::Call(n, _, args) => {
            if let Some((last, prefix)) = args.split_last() {
                format!(
                    "(.call {n:?} {} {})",
                    bundle(prefix.iter().map(actual)),
                    actual(last)
                )
            } else {
                format!("(.call {n:?} .atom .atom)")
            }
        }
        ExprNode::Invoke(f, args) => {
            if f.ty.takes_continuation() {
                let (token, prefix) = args.split_last().expect("checked CPS invocation");
                let pre = bundle(std::iter::once(expr(f)).chain(prefix.iter().map(expr)));
                return format!("(.invokeCps {pre} {})", expr(token));
            }
            let args = bundle(args.iter().map(expr));
            let tag = if matches!(f.ty, Type::Cont(..)) {
                "resume"
            } else {
                "bundle"
            };
            format!("(.{tag} {} {args})", expr(f))
        }
    }
}

impl Ready {
    /// Check with `lake env lean FILE.lean` after `lake build ContUse`.
    pub fn control_certificate(&self) -> String {
        let mut text = String::from("import ContUse\nopen Risp.ContUse\nnamespace Risp.ControlCertificate\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\ndef image : List Decl := [\n");
        for (idx, (name, f)) in self.functions().iter().enumerate() {
            if idx > 0 {
                text.push_str(",\n");
            }
            let ps = f
                .signature
                .params
                .iter()
                .map(|p| match &p.ty {
                    Type::Cont(_, r) => format!(
                        "(.cont {} {} {:?})",
                        p.id,
                        p.mode == Mode::Owned,
                        format!("{r:?}")
                    ),
                    _ => format!("(.data {})", p.id),
                })
                .collect::<Vec<_>>()
                .join(", ");
            write!(
                text,
                "  ⟨{name:?}, [{ps}], {:?}, {}⟩",
                format!("{:?}", f.signature.result),
                expr(&f.body)
            )
            .unwrap();
        }
        text.push_str(
            r#"
]
theorem checked : validate image = true := by decide
theorem normal_exits {d : Decl} {k : Nat} (mem : d ∈ image) (held : d.owner = some k) :
    ∀ p ∈ paths image k d.body, p.1 = false ∧ validExit (mode image) k p.2 :=
  all_normal_exits checked mem held
theorem at_most_once_in_image {d n finish} (run : Steps image (.running d) n finish) : n ≤ 1 := at_most_once checked run
theorem exactly_once_in_image {d n} (run : Steps image (.running d) n .normal) : n = 1 := once_on_normal_return checked run
#print axioms normal_exits
#print axioms exactly_once_in_image
end Risp.ControlCertificate
"#,
        );
        text
    }
}
