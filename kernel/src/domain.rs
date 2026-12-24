//! Independent structural-domain check used to classify failures. Resolution of
//! every body precedes type rejection, even when an earlier sibling is ill typed.
use super::*;
use std::cell::RefCell;
#[derive(Clone, Copy, PartialEq, Eq)]
enum Sort {
    Owned,
    FrameOwner,
    Handle,
    OutOfScope,
}
type Sorts = BTreeMap<String, Sort>;
struct Domain<'a> {
    global: &'a dyn Fn(&str) -> Option<Option<usize>>,
    outside: Option<(&'a Env, &'a RefCell<BTreeSet<String>>)>,
    gs: &'a [(String, bool)],
}
fn scope(ps: &[Param]) -> Sorts {
    ps.iter()
        .map(|p| {
            (
                p.name.clone(),
                match p.mode {
                    Mode::Shared => Sort::Handle,
                    Mode::Owned if p.ty.ground() => Sort::Owned,
                    _ => Sort::FrameOwner,
                },
            )
        })
        .collect()
}
impl Domain<'_> {
    fn binding(&self, t: &Tree, e: &Sorts, handle: bool) -> Result<()> {
        let n = t.atom()?;
        if let Some(sort) = e.get(n) {
            if *sort != Sort::OutOfScope && (*sort == Sort::Handle) == handle {
                return Ok(());
            }
        } else if let Some((env, used)) = self.outside {
            if let Some(binding) = env.get(n) {
                if matches!(binding, Binding::Handle(..)) == handle {
                    used.borrow_mut().insert(n.to_owned());
                    return Ok(());
                }
            }
        }
        Err(t.front(format!("unresolved or wrong binding sort: {n}")))
    }
    fn place(&self, t: &Tree, e: &Sorts) -> Result<()> {
        match &t.node {
            Node::Atom(_) => self.binding(t, e, false),
            Node::String(_) => Err(t.front("expected owner place")),
            Node::List(_) => match t.form()? {
                ("field", [p, i]) => {
                    self.place(p, e)?;
                    idx(i)?;
                    Ok(())
                }
                _ => Err(t.front("malformed owner place")),
            },
        }
    }
    fn callee(&self, n: &Tree, ts: &[Tree]) -> Result<()> {
        if (self.global)(n.atom()?) != Some(Some(ts.len())) {
            return Err(n.front("unresolved function or wrong type argument count"));
        }
        for k in ts {
            ty(k, self.gs)?;
        }
        Ok(())
    }
    fn actual(&self, t: &Tree, e: &Sorts) -> Result<()> {
        match t.form() {
            Ok(("share", [p])) => self.place(p, e),
            Ok(("reborrow", [r])) => self.binding(r, e, true),
            _ => self.expr(t, e),
        }
    }
    fn expr(&self, t: &Tree, e: &Sorts) -> Result<()> {
        if matches!(t.node, Node::String(_)) {
            return Ok(());
        }
        if let Node::Atom(n) = &t.node {
            return if matches!(n.as_str(), "#f" | "#t") || scalar_number(n).is_some() {
                Ok(())
            } else {
                self.binding(t, e, false)
            };
        }
        let (h, args) = t
            .list()?
            .split_first()
            .ok_or_else(|| t.front("empty expression"))?;
        if let Node::List(_) = h.node {
            match h.form()? {
                ("inst", [n, ts @ ..]) if !ts.is_empty() => self.callee(n, ts)?,
                _ => return Err(h.front("malformed instantiation")),
            }
            return args.iter().try_for_each(|a| self.actual(a, e));
        }
        match (h.atom()?, args) {
            ("@inspect", [value]) => self.expr(value, e),
            ("@after", [transfer, action]) => {
                self.expr(transfer, e)?;
                self.expr(action, e)
            }
            ("perform", [op, xs @ ..]) => {
                op.atom()?;
                xs.iter().try_for_each(|x| self.expr(x, e))
            }
            ("handle", [body, clauses @ ..]) if !clauses.is_empty() => {
                self.expr(body, e)?;
                for clause in clauses {
                    let (_, binders, body) = handlers::clause(clause)?;
                    let mut locals = e.clone();
                    for sort in locals.values_mut() {
                        if *sort != Sort::Owned {
                            *sort = Sort::OutOfScope;
                        }
                    }
                    for binder in binders {
                        locals.insert(name(binder)?, Sort::Owned);
                    }
                    Domain {
                        global: self.global,
                        outside: self.outside,
                        gs: &[],
                    }
                    .expr(body, &locals)?;
                }
                Ok(())
            }
            ("list", [element, xs @ ..]) => {
                ty(element, self.gs)?;
                xs.iter().try_for_each(|x| self.expr(x, e))
            }
            ("map-empty", [element]) => ty(element, self.gs).map(|_| ()),
            ("for-each", [binder, xs, body]) => {
                self.expr(xs, e)?;
                let mut locals = e.clone();
                locals.insert(name(binder)?, Sort::Owned);
                self.expr(body, &locals)
            }
            (op, xs) if script::arity(op) == Some(xs.len()) => {
                xs.iter().try_for_each(|x| self.expr(x, e))
            }
            (op @ ("ok" | "result-ok"), [value])
                if op == "result-ok" || (self.global)("ok").is_none() =>
            {
                self.expr(value, e)
            }
            (op @ ("err" | "result-err"), [k, msg])
                if op == "result-err" || (self.global)("err").is_none() =>
            {
                ty(k, self.gs)?;
                self.expr(msg, e)
            }
            ("from-tagged", [v]) => self.expr(v, e),
            ("from-checked", [v, msg]) => {
                self.expr(v, e)?;
                self.expr(msg, e)
            }
            ("match-result", [src, ok, err]) => {
                self.expr(src, e)?;
                for (arm, tag) in [(ok, "ok"), (err, "err")] {
                    let (binder, body) = result_check::arm(arm, tag)?;
                    let mut nested = e.clone();
                    nested.insert(name(binder)?, Sort::Owned);
                    self.expr(body, &nested)?;
                }
                Ok(())
            }
            ("unit", []) => Ok(()),
            ("quote", [d]) => quote(d).map(|_| ()),
            (op, xs) if host_signature(op).is_some_and(|(inputs, _)| inputs.len() == xs.len()) => {
                xs.iter().try_for_each(|x| self.expr(x, e))
            }
            ("symbol", [s]) => literal_id(s).map(|_| ()),
            ("field", _) => self.place(t, e),
            ("load", [r]) => self.binding(r, e, true),
            ("pair" | "cons" | "add" | "symbol-equal", [_, _])
            | ("is-zero" | "bool->datum" | "u32->datum" | "symbol->datum", [_])
            | ("if", [_, _, _])
            | ("resume", [_, _])
            | ("invoke", [_, ..]) => args.iter().try_for_each(|a| self.expr(a, e)),
            ("begin", [ss @ .., v]) => {
                let mut e = e.clone();
                for s in ss {
                    self.stmt(s, &mut e)?;
                }
                self.expr(v, &e)
            }
            ("fn-val", [n, ts @ ..]) => self.callee(n, ts),
            ("lambda" | "cont", [ps, r, b]) => {
                let ps = params(ps, &[], false)?;
                ty(r, &[])?;
                let mut locals = e.clone();
                for binding in locals.values_mut() {
                    if *binding != Sort::Owned {
                        *binding = Sort::OutOfScope;
                    }
                }
                locals.extend(scope(&ps));
                Domain {
                    global: self.global,
                    outside: self.outside,
                    gs: &[],
                }
                .expr(b, &locals)
            }
            (op @ ("match-ref" | "match-datum"), [s, arms @ ..]) if arms.len() == 5 => {
                let borrowed = op == "match-ref";
                if borrowed {
                    self.binding(s, e, true)?
                } else {
                    self.expr(s, e)?
                }
                for (a, tag) in arms.iter().zip(["nil", "bool", "num", "sym", "cons"]) {
                    let (op, args) = a.form()?;
                    if op != tag {
                        return Err(a.front("incorrect match arm order"));
                    }
                    match (tag, args) {
                        ("nil", [b]) => self.expr(b, e)?,
                        ("bool" | "num" | "sym" | "cons", [p, b]) => {
                            let mut e = e.clone();
                            let ns = p.list()?;
                            if ns.len() != if tag == "cons" { 2 } else { 1 } {
                                return Err(p.front("wrong pattern arity"));
                            }
                            let mut seen = BTreeSet::new();
                            for n in ns {
                                let n = name(n)?;
                                if !seen.insert(n.clone()) {
                                    return Err(p.front("duplicate pattern"));
                                }
                                e.insert(
                                    n,
                                    if tag == "cons" && borrowed {
                                        Sort::Handle
                                    } else {
                                        Sort::Owned
                                    },
                                );
                            }
                            self.expr(b, &e)?
                        }
                        _ => return Err(a.front("malformed match arm")),
                    }
                }
                Ok(())
            }
            (op, _) if reserved(op) => Err(t.front("malformed core expression")),
            _ => {
                self.callee(h, &[])?;
                args.iter().try_for_each(|a| self.actual(a, e))
            }
        }
    }
    fn stmt(&self, t: &Tree, e: &mut Sorts) -> Result<()> {
        match t.form()? {
            (kind @ ("let" | "let-mut" | "let-ok"), [n, v]) => {
                self.expr(v, e)?;
                e.insert(
                    name(n)?,
                    if kind == "let-mut" {
                        Sort::FrameOwner
                    } else {
                        Sort::Owned
                    },
                );
                Ok(())
            }
            (kind @ ("let" | "let-mut"), [n, k, v]) => {
                let n = name(n)?;
                let t = ty(k, self.gs)?;
                self.expr(v, e)?;
                e.insert(
                    n,
                    if kind == "let" && t.ground() {
                        Sort::Owned
                    } else {
                        Sort::FrameOwner
                    },
                );
                Ok(())
            }
            ("borrow", [n, m, p]) => {
                let n = name(n)?;
                match m.atom() {
                    Ok("shared" | "unique") => {}
                    _ => match m.form()? {
                        ("via", [v]) if (self.global)(v.atom()?) == Some(None) => {}
                        _ => return Err(m.front("unknown view or invalid borrow mode")),
                    },
                }
                self.place(p, e)?;
                e.insert(n, Sort::Handle);
                Ok(())
            }
            ("assign-root", [x, v]) => {
                self.binding(x, e, false)?;
                self.expr(v, e)
            }
            ("replace-place", [p, v]) => {
                self.place(p, e)?;
                self.expr(v, e)
            }
            ("write-ref", [r, v]) => {
                self.binding(r, e, true)?;
                self.expr(v, e)
            }
            ("touch", [r]) => self.binding(r, e, true),
            (op, _) if crate::RecordFormat::operation(op).is_some() && !op.starts_with("try-") => {
                self.expr(t, e)
            }
            ("for-each" | "perform" | "handle" | "resume", _) => self.expr(t, e),
            ("drop", [v]) => self.expr(v, e),
            (op, _) if matches!(host_signature(op), Some((_, Type::Unit))) => self.expr(t, e),
            _ => Err(t.front("invalid statement")),
        }
    }
}
fn view(l: &Tree, params: &Tree, ret: &Tree, body: &Tree) -> Result<()> {
    let life = match l.list()? {
        [a] => name(a)?,
        _ => return Err(l.front("one view lifetime required")),
    };
    let formal = match params.list()? {
        [p] => p,
        _ => return Err(params.front("one view formal required")),
    };
    let (n, inp) = match formal.list()? {
        [n, k] => (name(n)?, k),
        _ => return Err(formal.front("malformed view formal")),
    };
    let reference = |k: &Tree| -> Result<bool> {
        match k.form()? {
            (op @ ("ref" | "ref-mut"), [a, k]) if a.atom()? == life => {
                ty(k, &[])?;
                Ok(op == "ref-mut")
            }
            _ => Err(k.front("malformed view reference")),
        }
    };
    if reference(inp)? != reference(ret)? {
        return Err(ret.front("view changes reference mode"));
    }
    let mut scope = BTreeSet::from([n]);
    let mut tail = body;
    loop {
        match tail.form()? {
            ("let" | "let-mut", [n, k, c, b]) => {
                ty(k, &[])?;
                constant(c)?;
                scope.insert(name(n)?);
                tail = b
            }
            ("project", [n, fs @ ..]) => {
                if !scope.contains(n.atom()?) {
                    return Err(n.front("unknown view root"));
                }
                for i in fs {
                    idx(i)?;
                }
                return Ok(());
            }
            _ => return Err(tail.front("malformed view body")),
        }
    }
}
pub(super) fn check(trees: &[Tree]) -> Result<()> {
    let mut globals = BTreeMap::new();
    let mut bodies = vec![];
    for item in trees {
        let (op, a) = item.form()?;
        let (n, g) = match (op, a) {
            ("def", [n, g, p, r, b]) => {
                let gs = bounds(g)?;
                let ps = params(p, &gs, true)?;
                ty(r, &gs)?;
                let arity = gs.len();
                bodies.push((gs, ps, b));
                (name(n)?, Some(arity))
            }
            ("effect", [n, ..]) => (name(n)?, None),
            ("view", [n, l, p, r, b]) => {
                view(l, p, r, b)?;
                (name(n)?, None)
            }
            _ => return Err(item.front("invalid top-level item")),
        };
        if globals.insert(n, g).is_some() {
            return Err(item.front("duplicate global"));
        }
    }
    for (gs, ps, b) in bodies {
        Domain {
            global: &|n| globals.get(n).copied(),
            outside: None,
            gs: &gs,
        }
        .expr(b, &scope(&ps))?
    }
    Ok(())
}

/// Find free bindings using the same lexical resolver that classifies programs.
/// Nested lambdas carry their own bindings and can transitively use these captures.
pub(super) fn captures(
    sigs: &Signatures,
    ps: &[Param],
    body: &Tree,
    env: &Env,
) -> Result<BTreeSet<String>> {
    let used = RefCell::new(BTreeSet::new());
    let global = |n: &str| {
        sigs.functions
            .get(n)
            .map(|f| Some(f.generics.len()))
            .or_else(|| sigs.views.contains_key(n).then_some(None))
    };
    Domain {
        global: &global,
        gs: &[],
        outside: Some((env, &used)),
    }
    .expr(body, &scope(ps))?;
    Ok(used.into_inner())
}
