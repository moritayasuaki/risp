//! Static obligations for explicit CPS. The only introduction site is the
//! final actual of a checked CPS call; an existing token has exactly two uses
//! in the language: tail resume and tail transfer to another checked body.
use super::*;

pub(super) fn formal(t: &Tree, gs: &[(String, bool)]) -> Result<Type> {
    if let Ok(("Cont", [input, result])) = t.form() {
        return Ok(Type::Cont(
            Box::new(ty(input, gs)?),
            Box::new(ty(result, gs)?),
        ));
    }
    ty(t, gs)
}

pub(super) fn signature(t: &Tree, ps: &[Param], result: &Type) -> Result<()> {
    for (i, p) in ps.iter().enumerate() {
        if let Type::Cont(_, answer) = &p.ty {
            if i + 1 != ps.len() || p.mode != Mode::Owned {
                return Err(t.bad("a continuation must be the final immutable owned parameter"));
            }
            same(t, answer, result)?;
        }
    }
    Ok(())
}

impl Checker<'_> {
    pub(super) fn take_continuation(&mut self, t: &Tree, env: &Env) -> Result<Expr> {
        let Some(Binding::Owner(id, ty @ Type::Cont(..), false)) =
            t.atom().ok().and_then(|n| env.get(n))
        else {
            return Err(t.bad("expected an owned continuation parameter"));
        };
        let place = root(*id);
        self.emit(t, Event::Value(place.clone(), ty.clone(), false));
        self.control_uses += 1;
        Ok(Expr {
            offset: t.start,
            ty: ty.clone(),
            statement_offsets: vec![],
            node: ExprNode::Place(place, false),
        })
    }
    pub(super) fn control_actual(&mut self, t: &Tree, env: &Env) -> Result<Expr> {
        if let Ok(("cont", [ps, r, b])) = t.form() {
            let (ty, node) = self.literal_function(t, ps, r, b, env, true)?;
            Ok(Expr {
                offset: t.start,
                ty,
                node,
                statement_offsets: vec![],
            })
        } else {
            self.take_continuation(t, env)
        }
    }
}

fn is_token(e: &Expr, id: Id) -> bool {
    matches!(&e.node, ExprNode::Place(p,false) if matches!(e.ty,Type::Cont(..)) && p.root == id && p.fields.is_empty())
}

// Each required leaf must consume this exact binder. Counting the permitted
// syntactic uses lets us also reject a transfer inside any operand, statement,
// or loop without duplicating the traversal of every ordinary expression form.
fn tail_uses(e: &Expr, id: Id) -> Result<usize> {
    let bad = |message| err(Kind::StaticError, e.offset, message);
    match &e.node {
        ExprNode::Primitive(op, xs) if op == "@after" => tail_uses(&xs[0], id),
        ExprNode::Invoke(k, _) if is_token(k, id) => Ok(1),
        ExprNode::Invoke(f, xs)
            if f.ty.takes_continuation() && xs.last().is_some_and(|k| is_token(k, id)) =>
        {
            Ok(1)
        }
        ExprNode::Call(_, _, xs) if matches!(xs.last(), Some(Actual::Owned(k)) if is_token(k,id)) => {
            Ok(1)
        }
        ExprNode::If(_, yes, no) => Ok(tail_uses(yes, id)? + tail_uses(no, id)?),
        ExprNode::Match(_, arms) => arms
            .iter()
            .try_fold(0, |total, arm| Ok(total + tail_uses(&arm.expr, id)?)),
        ExprNode::Block(stmts, tail) => {
            if stmts.iter().any(|s| matches!(s, Stmt::BindOk(..))) {
                return Err(bad(
                    "let-ok can return without resuming; handle both result branches explicitly",
                ));
            }
            tail_uses(tail, id)
        }
        _ => Err(bad(
            "every normal CPS path must resume or tail-forward its continuation",
        )),
    }
}

pub(super) fn check_tail(e: &Expr, id: Id, uses: usize) -> Result<()> {
    if tail_uses(e, id)? != uses {
        return Err(err(
            Kind::StaticError,
            e.offset,
            "resume and forwarding a continuation require tail position",
        ));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use crate::{prepare, Kind, Type, Value};

    const TARGET: &str = "(def relay () ((v U32) (k (Cont U32 U32))) U32 (resume k v))";

    #[test]
    fn each_tail_branch_can_forward_or_resume_the_same_owner() {
        let program = format!(
            r#"{TARGET}
            (def choose () ((yes Bool) (k (Cont U32 U32))) U32
              (if yes (relay 41 k) (resume k 0)))
            (def run () ((yes Bool)) U32
              (choose yes (cont ((n U32)) U32 (add n 1))))"#
        );
        let ready = prepare(&program).unwrap();
        for (input, expected) in [(true, 42), (false, 1)] {
            assert_eq!(
                ready.invoke("run", &[], vec![Value::Bool(input)]).unwrap(),
                Value::U32(expected)
            );
        }
        assert!(ready.try_typing_certificate().is_err());
    }

    #[test]
    fn a_reusable_handler_can_capture_a_handler_and_forward_a_fresh_owner_each_call() {
        let ready = prepare(
            "(def once () ((k (Cont U32 U32))) U32 (resume k 2))
             (def wrap () ((f (Fn ((Cont U32 U32)) U32))) (Fn ((Cont U32 U32)) U32)
               (lambda ((k (Cont U32 U32))) U32 (invoke f k)))
             (def run () () U32 (begin
               (let g (wrap (fn-val once)))
               (add (invoke g (cont ((x U32)) U32 (add x 1)))
                    (invoke g (cont ((x U32)) U32 (add x 10))))))",
        )
        .unwrap();
        assert_eq!(ready.invoke("run", &[], vec![]).unwrap(), Value::U32(15));
    }

    #[test]
    fn indirect_forwarding_accounts_for_the_handler_and_each_stage_of_the_token() {
        let ready = prepare(
            "(def apply () ((f (Fn ((Cont U32 (Fn () U32))) (Fn () U32)))
                            (k (Cont U32 (Fn () U32)))) (Fn () U32)
               (invoke f k))",
        )
        .unwrap();
        assert_eq!(
            ready.effect_scheme("apply").unwrap().to_string(),
            "((row 0) (row 1))"
        );
        assert_eq!(
            ready.effect_scheme_at("apply", 1).unwrap().to_string(),
            "((row 0 1) (row 1 1))"
        );

        let unused =
            prepare("(def ignore () ((f (Fn ((Cont Unit Unit)) Unit))) Unit (unit))").unwrap();
        assert!(unused.uses_continuations());
        assert!(unused.try_typing_certificate().is_err());
    }

    #[test]
    fn no_bypass_via_erasure_alias_capture_or_early_return() {
        for body in [
            "0",
            "(if flag (resume k 1) 0)",
            "(begin (drop (resume k 1)) (resume k 2))",
            "(add 1 (resume k 2))",
            "(add 1 (relay 1 k))",
            "(begin (drop k) (resume k 1))",
            "(begin (let alias k) (resume alias 1))",
            "(begin (let k 0) k)",
            "(begin (borrow r shared k) (touch r) (resume k 1))",
            "(begin (let f (lambda ((x U32)) U32 (resume k x))) (resume k 1))",
            "(relay 0 (cont ((x U32)) U32 (resume k x)))",
            "(add 1 (invoke (fn-val relay) 1 k))",
            "(invoke (fn-val relay) (resume k 1) k)",
            "(invoke (begin (drop (resume k 1)) (fn-val relay)) 1 k)",
            "(begin (drop (cont ((x U32)) U32 x)) (resume k 1))",
            "(begin (for-each x (list U32 1) (begin (drop (resume k x)) (unit))) (resume k 2))",
        ] {
            let src = format!("{TARGET} (def bad () ((flag Bool) (k (Cont U32 U32))) U32 {body})");
            assert!(prepare(&src).is_err(), "{src}");
        }
        for invalid in [
            "(def bad () ((mut k (Cont U32 U32))) U32 (resume k 1))",
            "(def bad () ((shared k (Cont U32 U32))) U32 (resume k 1))",
            "(def bad () ((k (Cont U32 U32)) (flag Bool)) U32 (resume k 1))",
            "(def bad () ((k (Cont U32 U32))) Bool #t)",
            "(def bad () ((k (Cont U32 (Result U32)))) (Result U32) (begin (let-ok x (err U32 \"failed\")) (resume k x)))",
            "(def bad () ((x (List (Cont U32 U32)))) Unit (unit))",
            "(def id ((A)) ((x A)) A x) (def bad () () U32 ((inst id (Cont U32 U32)) 0))",
            "(def bad () () (Cont U32 U32) (cont ((x U32)) U32 x))",
            "(def bad () ((f (Fn ((Cont U32 U32) U32) U32))) Unit (unit))",
            "(def bad () ((f (Fn ((Cont U32 U32)) Bool))) Unit (unit))",
            "(def bad () () (Fn ((Cont U32 U32)) U32) (lambda ((k (Cont U32 U32))) U32 0))",
            "(def bad () () (Fn ((Cont U32 U32)) U32) (lambda ((mut k (Cont U32 U32))) U32 (resume k 0)))",
            "(def bad () ((f (Fn ((Cont Bool U32)) U32)) (k (Cont U32 U32))) U32 (invoke f k))",
            "(def bad () ((f (Fn ((Cont Bool U32)) U32))) U32 (invoke f (lambda ((b Bool)) U32 0)))",
        ] {
            assert!(prepare(invalid).is_err(), "{invalid}");
        }
    }

    #[test]
    fn portable_host_cannot_inject_control_tokens() {
        let ready = prepare(&format!(
            "{TARGET}
           (def consume ((A)) ((xs (List A))) Unit (unit))"
        ))
        .unwrap();
        let forged = Value::Continuation(0, "relay".into(), vec![]);
        assert_eq!(
            ready
                .invoke("relay", &[], vec![Value::U32(1), forged])
                .unwrap_err()
                .kind,
            Kind::InterfaceError
        );
        let forged_type = Type::Cont(Box::new(Type::U32), Box::new(Type::U32));
        assert_eq!(
            ready
                .invoke("consume", &[forged_type], vec![Value::List(vec![])])
                .unwrap_err()
                .kind,
            Kind::InterfaceError
        );
    }
}
