//! Serialize actual resolved operators as inert Lean data. All user spellings
//! appear only inside string literals. The structural checker reconstructs
//! lexical contexts, expected child interfaces and the declarative derivation.
use crate::*;

fn list(items: impl IntoIterator<Item = String>) -> String {
    format!("[{}]", items.into_iter().collect::<Vec<_>>().join(", "))
}
fn ty(t: &Type) -> String {
    match t {
        Type::Unit => ".unit".into(),
        Type::Bool => ".bool".into(),
        Type::U32 => ".word".into(),
        Type::String | Type::Bytes | Type::Json | Type::I64 | Type::F64 | Type::Date => {
            unreachable!("extension excluded before certificate serialization")
        }
        Type::Outcome(_) => unreachable!("Result is outside core certificates"),
        Type::Cont(..) => unreachable!("continuation modules have separate control certificates"),
        Type::Symbol => ".symbol".into(),
        Type::List(_) | Type::Map(_) => unreachable!("script collections have separate semantics"),
        Type::Datum => ".datum".into(),
        Type::Var(s) => format!("(.var {s:?})"),
        Type::Pair(a, b) => format!("(.pair {} {})", ty(a), ty(b)),
        Type::Fn(ps, r) => format!("(Ty.fn {} {})", list(ps.iter().map(ty)), ty(r)),
    }
}
fn path(p: &Place) -> String {
    format!(
        "⟨{}, {}⟩",
        p.root,
        list(p.fields.iter().map(|i| (i == &1).to_string()))
    )
}
fn signature(s: &Signature) -> String {
    let gs = list(
        s.generics
            .iter()
            .map(|(n, copy)| format!("({n:?}, {copy})")),
    );
    let ps = list(s.params.iter().map(|p| {
        format!(
            "⟨{}, .{}, {}⟩",
            p.id,
            match p.mode {
                Mode::Owned => "owned",
                Mode::Mut => "mutOwner",
                Mode::Shared => "shared",
            },
            ty(&p.ty)
        )
    }));
    format!("⟨{gs}, {ps}, {}⟩", ty(&s.result))
}
fn node(op: String, k: &Type, args: Vec<String>) -> String {
    format!("(node ({op}) (.value {}) {})", ty(k), list(args))
}
fn descriptor(op: String, k: &Type) -> String {
    format!("(node ({op}) (.descriptor {}) [])", ty(k))
}
fn stmts(mut next: String, ss: &[Stmt], k: &Type, module: &Ready) -> String {
    for s in ss.iter().rev() {
        next = match s {
            Stmt::Bind(id, m, t, e) => node(
                format!(".bind {id} {m} {} {}", ty(t), ty(k)),
                k,
                vec![expr(e, module), next],
            ),
            Stmt::Borrow {
                id,
                unique,
                input,
                via,
                ..
            } => {
                let via = via
                    .as_ref()
                    .map_or_else(|| "none".into(), |v| format!("(some {v:?})"));
                node(
                    format!(".borrow {id} {unique} {} {via} {}", path(input), ty(k)),
                    k,
                    vec![next],
                )
            }
            _ => {
                let (op, args) = match s {
                    Stmt::Drop(e) => (format!(".drop {}", ty(&e.ty)), vec![expr(e, module)]),
                    Stmt::Touch(id) => (format!(".touch {id}"), vec![]),
                    Stmt::Write(id, e) => (format!(".write {id}"), vec![expr(e, module)]),
                    Stmt::Assign(p, e) => (format!(".setRoot {}", p.root), vec![expr(e, module)]),
                    Stmt::Replace(p, e) => (format!(".replace {}", path(p)), vec![expr(e, module)]),
                    _ => unreachable!(),
                };
                node(
                    format!(".sequence {}", ty(k)),
                    k,
                    vec![node(op, &Type::Unit, args), next],
                )
            }
        }
    }
    next
}
fn quoted(d: &Datum) -> String {
    match d {
        Datum::Nil => ".nil".into(),
        Datum::Num(n) => format!("(.word {n})"),
        Datum::Bool(b) => format!("(.boolean {b})"),
        Datum::Sym(s) => format!("(.symbol {s:?})"),
        Datum::Cons(l, r) => format!("(.cons {} {})", quoted(l), quoted(r)),
    }
}
fn literal(v: &Value) -> String {
    match v {
        Value::Unit => ".unit".into(),
        Value::Bool(b) => format!("(.bool {b})"),
        Value::U32(n) => format!("(.word {n})"),
        Value::Symbol(s) => format!("(.symbol {s:?})"),
        Value::Datum(d) => format!("(.quoted {})", quoted(d)),
        _ => unreachable!("literal of internal type"),
    }
}
fn view_constant(e: &Expr) -> String {
    match &e.node {
        ExprNode::Literal(v) => format!("(.literal {})", literal(v)),
        ExprNode::Primitive(_, xs) => format!(
            "(.pair {} {})",
            view_constant(&xs[0]),
            view_constant(&xs[1])
        ),
        _ => unreachable!("not a checked view constant"),
    }
}
fn expr(e: &Expr, module: &Ready) -> String {
    let (op, args) = match &e.node {
        ExprNode::Literal(v) => {
            let lit = literal(v);
            (format!(".literal {lit}"), vec![])
        }
        ExprNode::Place(p, cp) => (format!(".owner {} {cp}", path(p)), vec![]),
        ExprNode::Load(id) => (format!(".load {id}"), vec![]),
        ExprNode::Primitive(op, args) => {
            let prim = match op.as_str() {
                "pair" => format!("(.pair {} {})", ty(&args[0].ty), ty(&args[1].ty)),
                "cons" => ".cons".into(),
                "bool->datum" => ".toBoolDatum".into(),
                "u32->datum" => ".toNumDatum".into(),
                "symbol->datum" => ".toSymDatum".into(),
                "add" => ".add".into(),
                "is-zero" => ".isZero".into(),
                "symbol-equal" => ".symbolEqual".into(),
                _ => unreachable!(),
            };
            (
                format!(".prim {prim}"),
                args.iter().map(|a| expr(a, module)).collect(),
            )
        }
        ExprNode::If(c, a, b) => (
            format!(".branch {}", ty(&e.ty)),
            vec![expr(c, module), expr(a, module), expr(b, module)],
        ),
        ExprNode::Block(ss, r) => (
            format!(".block {}", ty(&e.ty)),
            vec![stmts(expr(r, module), ss, &e.ty, module)],
        ),
        ExprNode::ForEach(..) => unreachable!("script collection excluded from core certificates"),
        ExprNode::Closure(..) => {
            unreachable!("closure extension excluded before certificate serialization")
        }
        ExprNode::Function(n, ts) => (
            format!(".pointer {n:?} {}", list(ts.iter().map(ty))),
            vec![],
        ),
        ExprNode::Invoke(f, xs) => {
            let ts = list(xs.iter().map(|x| ty(&x.ty)));
            let mut children = vec![expr(f, module)];
            children.extend(xs.iter().map(|x| expr(x, module)));
            (format!(".invoke {ts} {}", ty(&e.ty)), children)
        }
        ExprNode::Call(name, ts, xs) => {
            let sig = &module.functions()[name].signature;
            let children = xs
                .iter()
                .zip(&sig.params)
                .map(|(x, p)| match x {
                    Actual::Owned(e) => expr(e, module),
                    Actual::Share(q) => descriptor(
                        format!(".share {}", path(q)),
                        &p.ty.substitute(&sig.generics, ts),
                    ),
                    Actual::Reborrow(id) => descriptor(
                        format!(".reborrow {id}"),
                        &p.ty.substitute(&sig.generics, ts),
                    ),
                })
                .collect();
            (
                format!(".call {name:?} {}", list(ts.iter().map(ty))),
                children,
            )
        }
        ExprNode::Match(s, arms) => {
            let mut children = vec![];
            let rb = match s {
                Scrutinee::Outcome(_) => unreachable!("Result is outside core certificates"),
                Scrutinee::Shared(id) => format!("(some {id})"),
                Scrutinee::Owned(e) => {
                    children.push(expr(e, module));
                    "none".into()
                }
            };
            children.extend(arms.iter().map(|a| expr(&a.expr, module)));
            let ids = arms
                .iter()
                .flat_map(|a| a.binders.iter())
                .map(|id| id.to_string())
                .collect::<Vec<_>>()
                .join(",");
            (format!(".inspect ⟨{ids}⟩ {rb} {}", ty(&e.ty)), children)
        }
    };
    node(op, &e.ty, args)
}

impl Ready {
    /// Render a Lean file for callers of the original pure-core API. A program
    /// outside the profile renders a diagnostic that fails Lean elaboration.
    /// Use `try_typing_certificate` to handle that condition directly.
    pub fn typing_certificate(&self) -> String {
        self.try_typing_certificate().unwrap_or_else(|error| {
            format!("import Lean\nrun_cmd throwError {:?}\n", error.to_string())
        })
    }

    /// A Lean module whose theorem certifies structural typing of this resolved
    /// program. The certificate checks every ordinary and lifted function.
    pub fn try_typing_certificate(&self) -> Result<String> {
        if self.uses_host_extension() {
            return Err(err(
                Kind::InterfaceError,
                0,
                "the Lean typing certificate requires a module in the core language",
            ));
        }
        let mut content=String::from("import CoreTyping\nopen Risp.Core\nnamespace Risp.Certificate\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n");
        let defs = list(self.functions.iter().map(|(n, f)| {
            format!(
                "⟨{n:?}, {}, {}⟩",
                signature(&f.signature),
                expr(&f.body, self)
            )
        }));
        let views = list(self.views.iter().map(|(n, v)| {
            format!(
                "({n:?}, ⟨{}, {}, {}, {}, {}⟩)",
                v.unique,
                ty(&v.input),
                ty(&v.output),
                list(v.path.iter().map(|i| (i == &1).to_string())),
                list(v.locals.iter().map(|(_, _, e)| view_constant(e)))
            )
        }));
        content.push_str(&format!("def image : Module := ⟨{defs}, {views}⟩\n"));
        content.push_str("theorem typed (d : Definition) (mem : d ∈ image.defs) :\n  Typed image.program d.sig.vars (formals d.sig.params) d.body (.value d.sig.result) :=\n  validated_module image (by decide) d mem\n#print axioms typed\nend Risp.Certificate\n");
        Ok(content)
    }
}
