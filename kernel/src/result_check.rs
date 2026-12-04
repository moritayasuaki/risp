//! Check both Result arms and the success-only scope of a propagating binding.
use super::*;

pub(super) fn checked_type<'a>(at: &Tree, ty: &'a Type) -> Result<&'a Type> {
    if let Type::Pair(flag, payload) = ty {
        if **flag == Type::Bool {
            return Ok(payload);
        }
    }
    Err(at.bad("expected a checked (Pair Bool T)"))
}

pub(super) fn tagged(at: &Tree, value: Expr) -> Result<Expr> {
    if let Type::Pair(payload, msg) = checked_type(at, &value.ty)? {
        if **msg == Type::String {
            return Ok(Expr {
                ty: Type::Outcome(payload.clone()),
                offset: at.start,
                node: ExprNode::Primitive("#tagged".into(), vec![value]),
                statement_offsets: vec![],
            });
        }
    }
    Err(at.bad("expected a tagged (Pair Bool (Pair T String))"))
}

pub(super) fn arm<'a>(tree: &'a Tree, tag: &str) -> Result<(&'a Tree, &'a Tree)> {
    match tree.form()? {
        (op, [n, body]) if op == tag => Ok((n, body)),
        _ => Err(tree.front(format!("expected ({tag} name expression)"))),
    }
}

impl Checker<'_> {
    fn result_operand(&mut self, src: &Tree, env: &Env) -> Result<(Expr, Type)> {
        let value = self.expr(src, env)?;
        let v = match value.ty {
            Type::Outcome(_) => value,
            _ => tagged(src, value)?,
        };
        let Type::Outcome(item) = &v.ty else {
            unreachable!()
        };
        let item = (**item).clone();
        Ok((v, item))
    }

    pub(super) fn result_match(
        &mut self,
        src: &Tree,
        ok: &Tree,
        err: &Tree,
        env: &Env,
    ) -> Result<(Type, ExprNode)> {
        let (v, item) = self.result_operand(src, env)?;
        let mut arms = Vec::new();
        let mut flows = Vec::new();
        for (tree, tag, ty) in [(ok, "ok", item), (err, "err", Type::String)] {
            let (n, body) = arm(tree, tag)?;
            let mut nested = env.clone();
            let id = self.fresh();
            nested.insert(name(n)?, Binding::Owner(id, ty.clone(), false));
            let at = self.flow.len();
            self.emit(n, Event::Bind(root(id), ty));
            let expr = self.expr(body, &nested)?;
            flows.push(self.flow.split_off(at));
            arms.push(Arm {
                binders: vec![id],
                expr,
            });
        }
        same(err, &arms[1].expr.ty, &arms[0].expr.ty)?;
        self.flow.push(Flow::Fork(flows));
        Ok((
            arms[0].expr.ty.clone(),
            ExprNode::Match(Scrutinee::Outcome(Box::new(v)), arms),
        ))
    }

    pub(super) fn block_contents(
        &mut self,
        ss: &[Tree],
        last: &Tree,
        scope: &mut Env,
    ) -> Result<(Vec<Stmt>, Expr)> {
        let mut statements = Vec::with_capacity(ss.len());
        let mut continuations = Vec::new();
        for s in ss {
            if let Ok(("let-ok", [n, src])) = s.form() {
                let (v, item) = self.result_operand(src, scope)?;
                continuations.push(self.flow.len());
                let id = self.fresh();
                self.emit(n, Event::Bind(root(id), item.clone()));
                scope.insert(name(n)?, Binding::Owner(id, item, false));
                statements.push(Stmt::BindOk(id, v));
            } else {
                statements.push(self.stmt(s, scope)?);
            }
        }
        let tail = self.expr(last, scope)?;
        if !continuations.is_empty() && !matches!(tail.ty, Type::Outcome(_)) {
            return Err(last.bad("a begin containing let-ok must return a Result"));
        }
        if !continuations.is_empty() {
            let mut segments: Vec<_> = continuations
                .into_iter()
                .rev()
                .map(|start| self.flow.split_off(start))
                .collect();
            segments.reverse();
            self.flow.push(Flow::Checked(segments));
        }
        Ok((statements, tail))
    }
}
