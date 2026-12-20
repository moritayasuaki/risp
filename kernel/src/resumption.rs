//! Split the strict context of a handler resumption into an answer map.
//! The linear transfer is still the last operation of the lifted clause.
//! The map runs on the completed answer, outside the matching handler.
//! Both pieces go through ordinary capture, type, ownership and CPS checks.
use super::*;

fn tree(at: &Tree, node: Node) -> Tree {
    Tree {
        start: at.start,
        end: at.end,
        node,
    }
}
fn atom(at: &Tree, s: &str) -> Tree {
    tree(at, Node::Atom(s.into()))
}
fn list(at: &Tree, xs: Vec<Tree>) -> Tree {
    tree(at, Node::List(xs))
}
fn form(at: &Tree, op: &str, args: impl IntoIterator<Item = Tree>) -> Tree {
    list(at, std::iter::once(atom(at, op)).chain(args).collect())
}

// Only concrete answer types can be carried across a lifted closure boundary.
fn annotation(at: &Tree, ty: &Type) -> Result<Tree> {
    let part = |t: &Type| annotation(at, t);
    Ok(match ty {
        Type::Outcome(t) => form(at, "Result", [part(t)?]),
        Type::List(t) => form(at, "List", [part(t)?]),
        Type::Map(t) => form(at, "Map", [part(t)?]),
        Type::Pair(a, b) => form(at, "Pair", [part(a)?, part(b)?]),
        Type::Fn(args, r) => form(
            at,
            "Fn",
            [
                list(at, args.iter().map(part).collect::<Result<_>>()?),
                part(r)?,
            ],
        ),
        Type::Var(_) | Type::Cont(..) => {
            return Err(at.bad("a non-tail handler needs a closed answer type without Cont"))
        }
        Type::Bool => atom(at, "Bool"),
        Type::Unit => atom(at, "Unit"),
        Type::U32 => atom(at, "U32"),
        Type::I64 => atom(at, "I64"),
        Type::F64 => atom(at, "F64"),
        Type::Date => atom(at, "Date"),
        Type::Symbol => atom(at, "Symbol"),
        Type::Datum => atom(at, "Datum"),
        Type::Bytes => atom(at, "Bytes"),
        Type::Json => atom(at, "Json"),
        Type::String => atom(at, "String"),
    })
}

struct Split<'a> {
    key: &'a str,
    answer: &'a Type,
    err_is_function: bool,
    names: BTreeSet<&'a str>,
    next: usize,
}

impl Split<'_> {
    fn fresh(&mut self, at: &Tree) -> Tree {
        loop {
            self.next += 1;
            let name = format!("__risp_answer_{}", self.next);
            if !self.names.contains(name.as_str()) {
                return atom(at, &name);
            }
        }
    }

    fn direct(&self, t: &Tree) -> bool {
        matches!(t.form(), Ok(("resume", [k, _])) if k.atom().ok() == Some(self.key))
    }

    fn has(&self, t: &Tree) -> bool {
        if self.direct(t) {
            return true;
        }
        match t.form() {
            Ok(("quote" | "symbol" | "lambda" | "cont" | "handle" | "for-each", _)) => false,
            _ => t.list().is_ok_and(|xs| xs.iter().any(|x| self.has(x))),
        }
    }

    // Replace the hole with the completed answer and bind earlier operands
    // before transfer. Do not float a binding across another lexical scope.
    fn extract(&mut self, t: &mut Tree, answer: &Tree, prefix: &mut Vec<Tree>) -> Result<Tree> {
        if self.direct(t) {
            return Ok(std::mem::replace(t, answer.clone()));
        }
        let xs = t.list()?;
        let i = xs
            .iter()
            .position(|x| self.has(x))
            .ok_or_else(|| t.bad("expected a direct handler resume"))?;
        let op = xs[0].atom().unwrap_or("");
        let first = match op {
            "if" | "match-datum" | "match-result" if i == 1 => 1,
            "let" | "let-ok" | "let-mut" | "assign-root" | "replace-place" | "write-ref" => {
                xs.len() - 1
            }
            "perform" | "list" | "result-err" => 2,
            "err" if !self.err_is_function => 2,
            "if" | "begin" | "match-datum" | "match-result" | "match-ref" | "resume" | "fn-val"
            | "field" | "borrow" | "for-each" | "handle" | "cont" | "lambda" => {
                return Err(t.bad("place this resume in its own let binding in the clause"))
            }
            _ => 1,
        };
        if i < first {
            return Err(t.bad("resume must occur in a value position"));
        }
        let primitive = (script::arity(op) == Some(xs.len() - 1)).then(|| op.to_owned());
        let Node::List(xs) = &mut t.node else {
            unreachable!()
        };
        for (index, arg) in xs[first..i].iter_mut().enumerate() {
            if matches!(arg.form(), Ok(("share" | "reborrow", _))) {
                return Err(
                    arg.bad("a borrow cannot cross resume; bind the answer before borrowing")
                );
            }
            let name = self.fresh(arg);
            let value = std::mem::replace(arg, name.clone());
            let value = if primitive
                .as_deref()
                .is_some_and(|op| script::inspects(op, index))
            {
                form(&name, "@inspect", [value])
            } else {
                value
            };
            prefix.push(form(&name, "let", [name.clone(), value]));
        }
        self.extract(&mut xs[i], answer, prefix)
    }

    fn finish(&mut self, mut e: Tree, mut rest: Vec<Tree>, statement: bool) -> Result<Tree> {
        let answer = self.fresh(&e);
        let mut prefix = Vec::new();
        let discard = statement && self.direct(&e);
        let transfer = self.extract(&mut e, &answer, &mut prefix)?;
        if discard {
            e = form(&answer, "drop", [e]);
        }
        let action = if rest.is_empty() {
            e
        } else {
            rest.insert(0, e);
            form(&answer, "begin", rest)
        };
        let ty = annotation(&answer, self.answer)?;
        let param = list(&answer, vec![answer.clone(), ty.clone()]);
        let lambda = form(&answer, "lambda", [list(&answer, vec![param]), ty, action]);
        let tail = form(&answer, "@after", [transfer, lambda]);
        if prefix.is_empty() {
            return Ok(tail);
        }
        prefix.push(tail);
        Ok(form(&answer, "begin", prefix))
    }

    fn tail(&mut self, t: &Tree) -> Result<Tree> {
        if self.direct(t) || !self.has(t) {
            return Ok(t.clone());
        }
        match t.form() {
            Ok(("begin", [statements @ .., end])) => {
                let mut prefix = Vec::new();
                for (i, stmt) in statements.iter().enumerate() {
                    if self.has(stmt) {
                        let mut rest = statements[i + 1..].to_vec();
                        rest.push(end.clone());
                        prefix.push(self.finish(stmt.clone(), rest, true)?);
                        return Ok(form(t, "begin", prefix));
                    }
                    prefix.push(stmt.clone());
                }
                prefix.push(self.tail(end)?);
                Ok(form(t, "begin", prefix))
            }
            Ok(("if", [test, yes, no])) if !self.has(test) => Ok(form(
                t,
                "if",
                [test.clone(), self.tail(yes)?, self.tail(no)?],
            )),
            Ok((op @ ("match-result" | "match-datum" | "match-ref"), [src, arms @ ..]))
                if !self.has(src) =>
            {
                let mut parts = vec![src.clone()];
                for arm in arms {
                    let (last, init) = arm
                        .list()?
                        .split_last()
                        .ok_or_else(|| arm.front("empty match arm"))?;
                    let mut arm_parts = init.to_vec();
                    arm_parts.push(self.tail(last)?);
                    parts.push(list(arm, arm_parts));
                }
                Ok(form(t, op, parts))
            }
            _ => self.finish(t.clone(), Vec::new(), false),
        }
    }
}

pub(super) fn lower(rhs: &Tree, key: &str, answer: &Type, sigs: &Signatures) -> Result<Tree> {
    let mut split = Split {
        key,
        answer,
        err_is_function: sigs.functions.contains_key("err"),
        names: BTreeSet::new(),
        next: 0,
    };
    let mut todo = vec![rhs];
    while let Some(t) = todo.pop() {
        match &t.node {
            Node::List(xs) => todo.extend(xs),
            Node::Atom(s) => {
                split.names.insert(s);
            }
            _ => {}
        }
    }
    split.tail(rhs)
}
