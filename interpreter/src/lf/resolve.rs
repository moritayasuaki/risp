//! Establish LF grammar and lexical membership independently of proof inference.
use super::{binder, binder_name, error, name, numeral, BUILTIN_FAMILIES};
use risp_kernel::{Kind, Node, Ready, Result, Tree};
use std::collections::HashSet;

struct Names<'a> {
    kinds: HashSet<&'a str>,
    terms: HashSet<&'a str>,
    module: &'a Ready,
}

impl<'a> Names<'a> {
    fn formation(&self, t: &'a Tree, scope: &mut Vec<&'a str>, kind: bool) -> Result<()> {
        if kind && t.atom() == Ok("type") {
            return Ok(());
        }
        if let Ok(("Pi", [binding, body])) = t.form() {
            let (x, domain) = binder(binding)?;
            self.formation(domain, scope, false)?;
            scope.push(x);
            self.formation(body, scope, kind)?;
            scope.pop();
            return Ok(());
        }
        if kind {
            return Err(error(Kind::FrontError, t, "expected LF kind"));
        }
        let (head, args) = match &t.node {
            Node::Atom(s) => (s.as_str(), &[][..]),
            Node::String(_) => {
                return Err(error(
                    Kind::FrontError,
                    t,
                    "unexpected string literal in LF",
                ))
            }
            Node::List(_) => {
                let (name, args) = t.form()?;
                if args.is_empty() {
                    return Err(error(Kind::FrontError, t, "empty family application"));
                }
                (name, args)
            }
        };
        if !self.kinds.contains(head) {
            return Err(error(Kind::FrontError, t, "unresolved LF family"));
        }
        for arg in args {
            self.term(arg, scope)?
        }
        Ok(())
    }

    fn executable(&self, t: &Tree) -> Result<()> {
        let f = name(t)?;
        if self.module.functions().contains_key(f) || self.module.views().contains_key(f) {
            Ok(())
        } else {
            Err(error(Kind::FrontError, t, "unknown executable function"))
        }
    }

    fn term(&self, t: &'a Tree, scope: &mut Vec<&'a str>) -> Result<()> {
        if let Node::Atom(s) = &t.node {
            if risp_kernel::word_literal(s).is_some()
                || scope.contains(&s.as_str())
                || self.terms.contains(s.as_str())
            {
                return Ok(());
            }
            return Err(error(Kind::FrontError, t, "unresolved LF term"));
        }
        match t.form()? {
            ("the", [ty, x]) => {
                self.formation(ty, scope, false)?;
                self.term(x, scope)
            }
            ("lam", [x, e]) => {
                scope.push(binder_name(x)?);
                self.term(e, scope)?;
                scope.pop();
                Ok(())
            }
            ("app" | "cat", [f, a]) => {
                self.term(f, scope)?;
                self.term(a, scope)
            }
            (
                "core" | "by-affine" | "file-writer" | "by-write-file" | "writer-factory"
                | "by-writer-factory" | "write-target" | "by-write",
                [f],
            ) => self.executable(f),
            ("arg", [n]) => self.term(n, scope),
            ("str", [s]) if matches!(s.node, Node::String(_)) => Ok(()),
            ("by-run", [f, n, k]) => {
                self.executable(f)?;
                numeral(n)?;
                numeral(k)?;
                Ok(())
            }
            _ => Err(error(Kind::FrontError, t, "malformed LF term")),
        }
    }

    fn declaration(&mut self, t: &'a Tree) -> Result<()> {
        let (tag, args) = t.form()?;
        let (n, ty, term) = match (tag, args) {
            ("family" | "rule", [n, ty]) => (n, ty, None),
            ("theorem", [n, ty, term]) => (n, ty, Some(term)),
            _ => return Err(error(Kind::FrontError, t, "malformed LF declaration")),
        };
        let n = binder_name(n)?;
        if self.kinds.contains(n) || self.terms.contains(n) {
            return Err(error(Kind::FrontError, t, "duplicate LF declaration"));
        }
        self.formation(ty, &mut vec![], tag == "family")?;
        if let Some(e) = term {
            self.term(e, &mut vec![])?
        }
        if tag == "family" {
            self.kinds.insert(n);
        } else {
            self.terms.insert(n);
        }
        Ok(())
    }
}

pub(super) fn check(blocks: &[Tree], module: &Ready) -> Result<()> {
    let mut names = Names {
        kinds: BUILTIN_FAMILIES.iter().copied().collect(),
        terms: HashSet::new(),
        module,
    };
    for b in blocks {
        let ("lf", decls) = b.form()? else {
            return Err(error(Kind::FrontError, b, "expected LF block"));
        };
        for d in decls {
            names.declaration(d)?
        }
    }
    Ok(())
}
