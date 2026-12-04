//! Kernel §23. Check proof blocks in source order against a single prepared module.
//! Bound variables use de Bruijn indices. All semantic terms stored in a context
//! or signature have already been checked and normalized.
mod resolve;
use risp_kernel::{identifier, Error, Kind, Mode, Node, Ready, Result, Tree, Type};
use std::{collections::HashMap, rc::Rc};

type V = Rc<Form>;
type Context = Vec<(String, V)>;

#[derive(Debug)]
enum Form {
    Universe,
    Family(String, Vec<V>),
    Pi(V, V),
    Bound(usize),
    Rule(String),
    Word(u32),
    Core(String),
    // Module identity is implicit: no signature or conversion crosses modules.
    Evidence(String, u32, u32, u32),
    Lam(V),
    App(V, V),
}

fn family(name: &str, args: Vec<V>) -> V {
    Rc::new(Form::Family(name.to_owned(), args))
}

fn error(kind: Kind, tree: &Tree, message: &str) -> Error {
    Error {
        kind,
        offset: tree.start,
        message: message.to_owned(),
    }
}

fn name(tree: &Tree) -> Result<&str> {
    let atom = tree.atom()?;
    if identifier(atom) {
        Ok(atom)
    } else {
        Err(error(Kind::FrontError, tree, "expected an identifier"))
    }
}

fn binder_name(tree: &Tree) -> Result<&str> {
    let n = name(tree)?;
    match n {
        "lf" | "family" | "rule" | "theorem" | "type" | "Pi" | "lam" | "app" | "the" | "core"
        | "by-run" | "Word" | "WordFn" | "Returns" => {
            Err(error(Kind::FrontError, tree, "reserved LF binder name"))
        }
        _ => Ok(n),
    }
}

fn binder(tree: &Tree) -> Result<(&str, &Tree)> {
    match tree.list()? {
        [x, a] => Ok((binder_name(x)?, a)),
        _ => Err(error(
            Kind::FrontError,
            tree,
            "expected an LF binder (name domain)",
        )),
    }
}

fn numeral(tree: &Tree) -> Result<u32> {
    risp_kernel::word_literal(tree.atom()?)
        .ok_or_else(|| error(Kind::FrontError, tree, "expected a U32 numeral"))
}

// Opening removes the innermost binder. Weakening inserts 'amount' new binders.
#[derive(Clone, Copy)]
enum Change<'a> {
    Open(&'a V),
    Weaken(usize),
}

struct Proof<'a> {
    ready: &'a Ready,
    public: &'a [String],
    kinds: HashMap<String, V>,
    constants: HashMap<String, (V, V)>,
    replays: HashMap<(String, u32, u32), u32>,
    remaining: usize,
    offset: usize,
}

impl<'a> Proof<'a> {
    fn new(ready: &'a Ready, public: &'a [String]) -> Self {
        let universe = Rc::new(Form::Universe);
        let word = family("Word", vec![]);
        let word_fn = family("WordFn", vec![]);
        let returns = Rc::new(Form::Pi(
            word_fn,
            Rc::new(Form::Pi(
                word.clone(),
                Rc::new(Form::Pi(word, universe.clone())),
            )),
        ));
        Self {
            ready,
            public,
            kinds: HashMap::from([
                ("Word".into(), universe.clone()),
                ("WordFn".into(), universe),
                ("Returns".into(), returns),
            ]),
            constants: HashMap::new(),
            replays: HashMap::new(),
            remaining: 1_000_000,
            offset: 0,
        }
    }

    fn charge(&mut self, depth: usize) -> Result<()> {
        if depth > 256 || self.remaining == 0 {
            return Err(Error {
                kind: Kind::Limit,
                offset: self.offset,
                message: "Limit(proof): LF checking or conversion budget exhausted".into(),
            });
        }
        self.remaining -= 1;
        Ok(())
    }

    fn change(&mut self, term: &V, change: Change<'_>, cutoff: usize, d: usize) -> Result<V> {
        self.charge(d)?;
        let changed = match &**term {
            Form::Bound(i) if *i >= cutoff => match change {
                Change::Weaken(amount) => Form::Bound(i + amount),
                Change::Open(arg) if *i == cutoff => {
                    if cutoff == 0 {
                        return Ok(arg.clone());
                    }
                    return self.change(arg, Change::Weaken(cutoff), 0, d + 1);
                }
                Change::Open(_) => Form::Bound(i - 1),
            },
            Form::Pi(a, b) => Form::Pi(
                self.change(a, change, cutoff, d + 1)?,
                self.change(b, change, cutoff + 1, d + 1)?,
            ),
            Form::Lam(b) => Form::Lam(self.change(b, change, cutoff + 1, d + 1)?),
            Form::Family(n, xs) if !xs.is_empty() => {
                let args = xs
                    .iter()
                    .map(|x| self.change(x, change, cutoff, d + 1))
                    .collect::<Result<_>>()?;
                Form::Family(n.clone(), args)
            }
            Form::App(f, a) => {
                let f = self.change(f, change, cutoff, d + 1)?;
                let a = self.change(a, change, cutoff, d + 1)?;
                return self.apply(f, a, d + 1);
            }
            _ => return Ok(term.clone()),
        };
        Ok(Rc::new(changed))
    }

    fn apply(&mut self, f: V, a: V, d: usize) -> Result<V> {
        if let Form::Lam(body) = &*f {
            self.change(body, Change::Open(&a), 0, d + 1)
        } else {
            Ok(Rc::new(Form::App(f, a)))
        }
    }

    fn equal(&mut self, a: &V, b: &V, d: usize) -> Result<bool> {
        self.charge(d)?;
        if Rc::ptr_eq(a, b) {
            return Ok(true);
        }
        Ok(match (&**a, &**b) {
            (Form::Universe, Form::Universe) => true,
            (Form::Family(a, xs), Form::Family(b, ys)) if a == b && xs.len() == ys.len() => {
                for (x, y) in xs.iter().zip(ys) {
                    if !self.equal(x, y, d + 1)? {
                        return Ok(false);
                    }
                }
                true
            }
            (Form::Lam(x), Form::Lam(y)) => self.equal(x, y, d + 1)?,
            (Form::Pi(x, a), Form::Pi(y, b)) | (Form::App(x, a), Form::App(y, b)) => {
                self.equal(x, y, d + 1)? && self.equal(a, b, d + 1)?
            }
            (Form::Bound(x), Form::Bound(y)) => x == y,
            (Form::Core(x), Form::Core(y)) | (Form::Rule(x), Form::Rule(y)) => x == y,
            (Form::Word(x), Form::Word(y)) => x == y,
            (Form::Evidence(f, n, m, k), Form::Evidence(g, x, y, j)) => {
                (f, n, m, k) == (g, x, y, j)
            }
            _ => false,
        })
    }

    // Kinds and types share dependent products, while only kinds end in 'type'.
    fn formation(&mut self, tree: &Tree, ctx: &mut Context, kind: bool, d: usize) -> Result<V> {
        self.charge(d)?;
        let (head, args) = match &tree.node {
            Node::Atom(x) if kind && x == "type" => return Ok(Rc::new(Form::Universe)),
            Node::Atom(x) => (x.as_str(), &[][..]),
            Node::String(_) => {
                return Err(error(
                    Kind::FrontError,
                    tree,
                    "unexpected string literal in LF",
                ))
            }
            Node::List(_) => {
                let (h, args) = tree.form()?;
                if args.is_empty() {
                    return Err(error(Kind::FrontError, tree, "empty LF application"));
                }
                (h, args)
            }
        };
        if head == "Pi" {
            let (binding, body) = match args {
                [x, b] => (x, b),
                _ => return Err(error(Kind::FrontError, tree, "malformed Pi")),
            };
            let (x, a) = binder(binding)?;
            let domain = self.formation(a, ctx, false, d + 1)?;
            ctx.push((x.to_owned(), domain.clone()));
            let body = self.formation(body, ctx, kind, d + 1)?;
            ctx.pop();
            return Ok(Rc::new(Form::Pi(domain, body)));
        }
        if kind {
            return Err(error(Kind::FrontError, tree, "expected an LF kind"));
        }
        let mut expected = self
            .kinds
            .get(head)
            .cloned()
            .ok_or_else(|| error(Kind::FrontError, tree, "unknown LF family"))?;
        let mut values = Vec::new();
        for arg in args {
            if let Form::Pi(dom, cod) = &*expected {
                let value = self.term(arg, ctx, dom, d + 1)?;
                expected = self.change(cod, Change::Open(&value), 0, d + 1)?;
                values.push(value);
            } else {
                return Err(error(Kind::StaticError, arg, "too many family indices"));
            }
        }
        if !matches!(*expected, Form::Universe) {
            return Err(error(Kind::StaticError, tree, "missing family index"));
        }
        Ok(family(head, values))
    }

    fn term(&mut self, t: &Tree, ctx: &mut Context, expected: &V, d: usize) -> Result<V> {
        self.charge(d)?;
        if let Ok(("lam", [x, body])) = t.form() {
            let x = binder_name(x)?;
            if let Form::Pi(domain, codomain) = &**expected {
                ctx.push((x.to_owned(), domain.clone()));
                let body = self.term(body, ctx, codomain, d + 1)?;
                ctx.pop();
                return Ok(Rc::new(Form::Lam(body)));
            }
            return Err(error(
                Kind::StaticError,
                t,
                "lambda needs an expected Pi type",
            ));
        }
        let (value, actual) = self.infer(t, ctx, d + 1)?;
        if !self.equal(&actual, expected, d + 1)? {
            return Err(error(Kind::StaticError, t, "LF type mismatch"));
        }
        Ok(value)
    }

    fn function(&self, tree: &Tree) -> Result<String> {
        let f = name(tree)?;
        let fun = match self.ready.functions().get(f) {
            Some(fun) => fun,
            None if self.ready.views().contains_key(f) => {
                return Err(error(
                    Kind::StaticError,
                    tree,
                    "a view is ineligible for core",
                ))
            }
            None => return Err(error(Kind::FrontError, tree, "unknown executable function")),
        };
        if self.ready.may_perform_io(f) {
            return Err(error(
                Kind::StaticError,
                tree,
                "LF core functions must be free of host effects",
            ));
        }
        let sig = &fun.signature;
        if !self.public.iter().any(|p| p == f)
            || !sig.generics.is_empty()
            || sig.result != Type::U32
            || !matches!(&sig.params[..], [p] if p.mode != Mode::Shared && p.ty == Type::U32)
        {
            return Err(error(
                Kind::StaticError,
                tree,
                "core needs a public, monomorphic owned U32 to U32 function",
            ));
        }
        Ok(f.to_owned())
    }

    fn infer(&mut self, t: &Tree, ctx: &mut Context, d: usize) -> Result<(V, V)> {
        self.charge(d)?;
        if let Node::Atom(x) = &t.node {
            if let Some(n) = risp_kernel::word_literal(x) {
                return Ok((Rc::new(Form::Word(n)), family("Word", vec![])));
            }
            if let Some((i, (_, ty))) = ctx.iter().rev().enumerate().find(|(_, (n, _))| n == x) {
                return Ok((
                    Rc::new(Form::Bound(i)),
                    self.change(ty, Change::Weaken(i + 1), 0, d + 1)?,
                ));
            }
            return self
                .constants
                .get(x)
                .cloned()
                .ok_or_else(|| error(Kind::FrontError, t, "unknown LF term"));
        }
        match t.form()? {
            ("the", [ty, body]) => {
                let ty = self.formation(ty, ctx, false, d + 1)?;
                Ok((self.term(body, ctx, &ty, d + 1)?, ty))
            }
            ("app", [f, a]) => {
                let (f, ty) = self.infer(f, ctx, d + 1)?;
                if let Form::Pi(domain, codomain) = &*ty {
                    let a = self.term(a, ctx, domain, d + 1)?;
                    let result_ty = self.change(codomain, Change::Open(&a), 0, d + 1)?;
                    Ok((self.apply(f, a, d + 1)?, result_ty))
                } else {
                    Err(error(Kind::StaticError, t, "application needs a Pi type"))
                }
            }
            ("lam", [x, _]) => {
                binder_name(x)?;
                Err(error(
                    Kind::StaticError,
                    t,
                    "lambda needs an expected Pi type",
                ))
            }
            ("core", [f]) => Ok((
                Rc::new(Form::Core(self.function(f)?)),
                family("WordFn", vec![]),
            )),
            ("by-run", [fun, arg, bound]) => {
                let f = self.function(fun)?;
                let n = numeral(arg)?;
                let k = numeral(bound)?;
                let key = (f.clone(), n, k);
                let m = if let Some(m) = self.replays.get(&key) {
                    *m
                } else {
                    let result = self.ready.replay_word(&f, n, k).map_err(|mut e| {
                        e.offset = t.start;
                        e
                    })?;
                    self.replays.insert(key, result);
                    result
                };
                let ty = family(
                    "Returns",
                    vec![
                        Rc::new(Form::Core(f.clone())),
                        Rc::new(Form::Word(n)),
                        Rc::new(Form::Word(m)),
                    ],
                );
                Ok((Rc::new(Form::Evidence(f, n, m, k)), ty))
            }
            _ => Err(error(Kind::FrontError, t, "malformed LF term")),
        }
    }

    fn declare(&mut self, t: &Tree) -> Result<()> {
        self.offset = t.start;
        let (tag, args) = t.form()?;
        let (n, ty, body) = match (tag, args) {
            ("rule" | "family", [n, ty]) => (n, ty, None),
            ("theorem", [n, ty, body]) => (n, ty, Some(body)),
            _ => return Err(error(Kind::FrontError, t, "malformed LF declaration")),
        };
        let n = binder_name(n)?.to_owned();
        if self.kinds.contains_key(&n) || self.constants.contains_key(&n) {
            return Err(error(Kind::FrontError, t, "duplicate LF declaration"));
        }
        let ty = self.formation(ty, &mut vec![], tag == "family", 0)?;
        if tag == "family" {
            self.kinds.insert(n, ty);
            return Ok(());
        }
        let value = if let Some(body) = body {
            self.term(body, &mut vec![], &ty, 0)?
        } else {
            let mut head = &*ty;
            while let Form::Pi(_, b) = head {
                head = b;
            }
            if !matches!(head,Form::Family(h,_) if !matches!(h.as_str(),"Word"|"WordFn"|"Returns"))
            {
                return Err(error(
                    Kind::StaticError,
                    t,
                    "a rule must conclude in a user family",
                ));
            }
            Rc::new(Form::Rule(n.clone()))
        };
        self.constants.insert(n, (value, ty));
        Ok(())
    }
}

/// Check all proof blocks against the residual module and its public map.
pub(crate) fn check(blocks: &[Tree], ready: &Ready, public: &[String]) -> Result<()> {
    resolve::check(blocks, ready)?;
    let mut proof = Proof::new(ready, public);
    for block in blocks {
        let (tag, decls) = block.form()?;
        if tag != "lf" {
            return Err(error(Kind::FrontError, block, "expected LF block"));
        }
        for declaration in decls {
            proof.declare(declaration)?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use risp_kernel::{prepare, read};

    fn inspect(src: &str, public: &[String]) -> Result<()> {
        let ready = prepare(
            "(def inc () ((x U32)) U32 (add x 1))
                             (def same () ((x U32)) U32 (add x 1))
                             (def b () () Bool #t)",
        )?;
        check(&read(src)?, &ready, public)
    }

    #[test]
    fn replay_exact_module_input_and_identity() {
        let public = ["inc".to_string(), "same".to_string(), "b".to_string()];
        let good = "(lf (theorem inc-at-41 (Returns (core inc) 41 42) (by-run inc 41 3)))";
        inspect(good, &public).unwrap();
        for bad in [
            good.replace("41 42", "41 43"),
            good.replace("41 3)", "41 2)"),
            good.replace("(by-run inc", "(by-run same"),
            good.replace("(by-run inc", "(by-run b"),
        ] {
            assert_eq!(
                inspect(&bad, &public).unwrap_err().kind,
                Kind::StaticError,
                "{bad}"
            );
        }
        assert_eq!(inspect(good, &[]).unwrap_err().kind, Kind::StaticError);
        assert_eq!(
            inspect(&good.replace("core inc", "core absent"), &public)
                .unwrap_err()
                .kind,
            Kind::FrontError
        );
    }

    #[test]
    fn dependent_conversion_and_declaration_order() {
        let good = "(lf (family P (Pi (x Word) type))
                        (rule intro (Pi (n Word) (P n)))
                        (theorem first (Pi (x Word) (Pi (y Word) Word))
                            (lam x (lam y x))))
                    (lf (theorem use (Pi (n Word) (P n))
                         (lam z (app intro (app (app first z) 042))))
                        (family Rel (Pi (f (Pi (n Word) Word)) type))
                        (rule identity (Rel (the (Pi (z Word) Word) (lam w w))))
                        (theorem converted (Rel (the (Pi (a Word) Word)
                          (lam x (app (the (Pi (b Word) Word) (lam y y)) x)))) identity))";
        inspect(good, &[]).unwrap();
        for bad in [
            good.replace("(lam x (lam y x))", "(lam x (lam x x))"),
            good.replace("(lam y y)", "(lam y 12)"),
        ] {
            assert_eq!(inspect(&bad, &[]).unwrap_err().kind, Kind::StaticError);
        }
        let twice = "(lf (family F type)) (lf (theorem F Word 1))";
        assert_eq!(inspect(twice, &[]).unwrap_err().kind, Kind::FrontError);
        let forward = "(lf (theorem y Word x) (theorem x Word 1))";
        assert_eq!(inspect(forward, &[]).unwrap_err().kind, Kind::FrontError);
    }

    #[test]
    fn protected_rules_and_opaque_evidence() {
        for conclusion in [
            "Word",
            "WordFn",
            "(Pi (x Word) Word)",
            "(Pi (f WordFn) (Returns f 1 2))",
        ] {
            let src = format!("(lf (rule fake {conclusion}))");
            assert_eq!(inspect(&src, &[]).unwrap_err().kind, Kind::StaticError);
        }
        let src = "(lf (family Seen (Pi (p (Returns (core inc) 1 2)) type))
                       (rule witness (Seen (by-run inc 1 3)))
                       (theorem preserved (Seen (by-run inc 1 4)) witness))";
        let public = ["inc".to_owned()];
        assert_eq!(inspect(src, &public).unwrap_err().kind, Kind::StaticError);
        inspect(&src.replace("inc 1 4", "inc 1 03"), &public).unwrap();
    }

    #[test]
    fn kind_application_and_proof_resource_limit() {
        for (src, kind) in [
            (
                "(lf (family P (Pi (x Word) type)) (rule r P))",
                Kind::StaticError,
            ),
            ("(lf (family P type) (rule r (P 0)))", Kind::StaticError),
            ("(lf (family P type) (rule r (P)))", Kind::FrontError),
            ("(lf (rule rl (Pi (Word Word) Word)))", Kind::FrontError),
            ("(lf (family F (Pi (n Word) Word)))", Kind::FrontError),
        ] {
            assert_eq!(inspect(src, &[]).unwrap_err().kind, kind, "{src}");
        }
        let ready = prepare("").unwrap();
        let mut proof = Proof::new(&ready, &[]);
        proof.remaining = 2;
        let trees = read("(theorem id (Pi (x Word) Word) (lam x x))").unwrap();
        let err = proof.declare(&trees[0]).unwrap_err();
        assert_eq!(err.kind, Kind::Limit);
        assert!(err.message.contains("Limit(proof)"));
    }
}
