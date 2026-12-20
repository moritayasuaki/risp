//! Algebraic operations use a separate namespace from host primitives. Only
//! checked clauses can synthesize the internal dispatch markers below.
use super::*;

pub(super) fn declare(
    ops: &mut BTreeMap<String, (Vec<Type>, Type)>,
    item: &Tree,
    family: &str,
    declarations: &[Tree],
) -> Result<()> {
    if declarations.is_empty() {
        return Err(item.front("an effect needs at least one operation"));
    }
    let data = |t: &Tree| {
        let k = ty(t, &[])?;
        if k.contains_continuation() {
            return Err(t.bad("operation payloads and answers cannot contain a continuation"));
        }
        Ok(k)
    };
    for declaration in declarations {
        let [op, inputs, output] = declaration.list()? else {
            return Err(declaration.front("expected (operation (Input ...) Output)"));
        };
        let key = format!("{family}.{}", literal_id(op)?);
        let inputs = inputs.list()?.iter().map(data).collect::<Result<_>>()?;
        if ops.insert(key, (inputs, data(output)?)).is_some() {
            return Err(op.front("duplicate operation in effect"));
        }
    }
    Ok(())
}

pub(super) fn clause(t: &Tree) -> Result<(&Tree, &[Tree], &Tree)> {
    let [op, args, body] = t.list()? else {
        return Err(t.front("expected (Effect.operation (arg ... k) body)"));
    };
    Ok((op, args.list()?, body))
}

impl Checker<'_> {
    fn operation(&self, op: &Tree) -> Result<(Vec<Type>, Type)> {
        let key = op.atom()?;
        self.sigs
            .operations
            .get(key)
            .cloned()
            .ok_or_else(|| op.front(format!("unknown effect operation {key}")))
    }

    pub(super) fn perform(
        &mut self,
        op: &Tree,
        args: &[Tree],
        env: &Env,
    ) -> Result<(Type, ExprNode)> {
        let (inputs, output) = self.operation(op)?;
        if inputs.len() != args.len() {
            return Err(op.bad(format!("{} takes {} arguments", op.atom()?, inputs.len())));
        }
        let args = args
            .iter()
            .zip(&inputs)
            .map(|(t, k)| self.expected(t, env, k))
            .collect::<Result<_>>()?;
        Ok((
            output,
            ExprNode::Primitive(format!("@perform:{}", op.atom()?), args),
        ))
    }

    pub(super) fn handled(
        &mut self,
        body: &Tree,
        clauses: &[Tree],
        env: &Env,
    ) -> Result<(Type, ExprNode)> {
        // Type the protected expression to learn the answer seen by a non-tail
        // resume. At runtime clause captures still move before this body runs.
        let (value, body_flow) = self.branch(body, env)?;
        let mut keys = Vec::new();
        let mut args = Vec::new();
        let mut handled = BTreeSet::new();
        for t in clauses {
            let (op, binders, rhs) = clause(t)?;
            let key = op.atom()?;
            let (mut types, output) = self.operation(op)?;
            if !handled.insert(key) {
                return Err(op.front(format!("duplicate handler for {key}")));
            }
            if binders.len() != types.len() + 1 {
                return Err(t.bad(format!(
                    "handler for {key} needs {} arguments and a continuation",
                    types.len()
                )));
            }
            // The internal transfer returns B to perform. If the source
            // consumes the answer T, lower also builds a checked T -> T
            // function for the remainder of that clause.
            types.push(Type::Cont(
                Box::new(output.clone()),
                Box::new(output.clone()),
            ));
            let mut seen = BTreeSet::new();
            let mut ps = vec![];
            for (n, ty) in binders.iter().zip(types) {
                let name = name(n)?;
                if !seen.insert(name.clone()) {
                    return Err(n.front("duplicate handler binder"));
                }
                ps.push(Param {
                    id: ps.len(),
                    name,
                    ty,
                    mode: Mode::Owned,
                });
            }
            let lowered =
                super::resumption::lower(rhs, &ps.last().unwrap().name, &value.ty, self.sigs)?;
            let (ty, node) = self.lift_function(t, ps, output, &lowered, env, false)?;
            keys.push(key);
            args.push(Expr {
                offset: t.start,
                ty,
                node,
                statement_offsets: vec![],
            });
        }
        self.flow.extend(body_flow);
        let result = value.ty.clone();
        args.push(value);
        Ok((
            result,
            ExprNode::Primitive(format!("@handle:{}", keys.join(",")), args),
        ))
    }
}
