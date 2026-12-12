//! Phase-indexed checking and hygienic package construction (Kernel §§13–15).
use crate::tree::{atom, error, form, list, show};
use risp_kernel::{identifier, Kind, Node, Result, Tree};
use std::collections::{BTreeMap, BTreeSet};

const SCALARS: &[&str] = &["Unit", "Bool", "U32", "Symbol"];
const RESERVED: &str = "staged base emit Code code splice lift glet fold-u32 def view Unit Bool U32 I64 F64 Date Symbol String print eprint read-line next-line read-file write-file signal-pending Datum Json Bytes Copy Pair Result match-result let-ok from-tagged from-checked List Map for-each Fn Cont mut ref ref-mut project field if begin let let-mut borrow assign-root replace-place write-ref touch drop shared unique via share reborrow unit symbol quote pair cons add is-zero symbol-equal bool->datum u32->datum symbol->datum lambda invoke cont resume load fn-val inst match-datum match-ref nil bool num sym";

type Scope = BTreeMap<String, String>;
type Env = BTreeMap<String, Value>;

fn binder(t: &Tree) -> Result<&str> {
    let s = t.atom()?;
    if identifier(s)
        && !risp_kernel::is_script_primitive(s)
        && !risp_kernel::is_host_primitive(s)
        && !RESERVED.split_whitespace().any(|k| k == s)
    {
        Ok(s)
    } else {
        Err(error(t, Kind::FrontError, "invalid staged binding name"))
    }
}

fn front(t: &Tree) -> risp_kernel::Error {
    error(t, Kind::FrontError, "malformed staged syntax")
}

fn same(t: &Tree, expected: &str, got: &str) -> Result<()> {
    if got == expected {
        Ok(())
    } else {
        Err(error(
            t,
            Kind::StaticError,
            format!("expected {expected}, obtained {got}"),
        ))
    }
}

fn code_type(args: &[Tree], result: &Tree) -> String {
    show(&form("Code", [list(args.to_vec()), result.clone()]))
}

fn check_type(t: &Tree, remaining: usize) -> Result<()> {
    match &t.node {
        Node::Atom(s)
            if SCALARS.contains(&s.as_str())
                || (remaining == 0
                    && matches!(
                        s.as_str(),
                        "String" | "Datum" | "Json" | "Bytes" | "Date" | "I64" | "F64"
                    )) =>
        {
            Ok(())
        }
        Node::List(xs) => match xs.as_slice() {
            [op, item] if remaining == 0 && matches!(op.atom()?, "List" | "Map" | "Result") => {
                check_type(item, 0)
            }
            [op, a, b] if remaining == 0 && matches!(op.atom()?, "Pair" | "Cont") => {
                check_type(a, 0)?;
                check_type(b, 0)
            }
            [op, ps, r]
                if (remaining > 0 && op.atom()? == "Code")
                    || (remaining == 0 && op.atom()? == "Fn") =>
            {
                let child = remaining.saturating_sub(1);
                for p in ps.list()? {
                    check_type(p, child)?;
                }
                check_type(r, child)
            }
            _ => Err(front(t)),
        },
        _ => Err(front(t)),
    }
}

fn parameters(t: &Tree, remaining: usize) -> Result<(Scope, Vec<Tree>)> {
    let mut scope = Scope::new();
    let mut types = vec![];
    for p in t.list()? {
        let (n, ty) = match p.list()? {
            [n, ty] => (n, ty),
            [m, n, ty] if remaining == 0 && m.atom()? == "mut" => (n, ty),
            _ => return Err(front(p)),
        };
        let n = binder(n)?;
        check_type(ty, remaining)?;
        if scope.insert(n.into(), show(ty)).is_some() {
            return Err(error(p, Kind::FrontError, "duplicate template parameter"));
        }
        types.push(ty.clone());
    }
    Ok((scope, types))
}

fn definition(name: &str, params: &Tree, result: &Tree, body: Tree) -> Tree {
    form(
        "def",
        [
            atom(name),
            list(vec![]),
            params.clone(),
            result.clone(),
            body,
        ],
    )
}

fn forwarding(name: &str, callee: &str, params: &Tree, result: &Tree) -> Tree {
    let vars = params
        .list()
        .unwrap()
        .iter()
        .map(|p| p.list().unwrap()[0].clone());
    definition(name, params, result, form(callee, vars))
}

fn owned_params(args: &[Tree]) -> Tree {
    list(
        args.iter()
            .enumerate()
            .map(|(i, t)| list(vec![atom(format!("arg{i}")), t.clone()]))
            .collect(),
    )
}

#[derive(Clone)]
enum Value {
    Scalar(Tree),
    Package(usize),
}

struct Package {
    origin: crate::Origin,
    name: String,
    params: Tree,
    result: Tree,
    body: Tree,
}

struct Build {
    depth: usize,
    used: BTreeSet<String>,
    serial: usize,
    written: Vec<Tree>,
    packages: Vec<Package>,
    slots: BTreeMap<String, usize>,
    remaining: usize,
    call_depth: usize,
    type_error: Option<risp_kernel::Error>,
}

impl Build {
    fn fresh(&mut self) -> String {
        loop {
            let name = format!("__risp_stage_{}", self.serial);
            self.serial += 1;
            if self.used.insert(name.clone()) {
                return name;
            }
        }
    }

    fn tick(&mut self, t: &Tree) -> Result<()> {
        self.remaining = self
            .remaining
            .checked_sub(1)
            .ok_or_else(|| error(t, Kind::Limit, "Limit(build)"))?;
        Ok(())
    }

    // Continue resolving other branches after a type mismatch. An unresolved
    // name elsewhere still puts the complete module outside the source domain.
    fn expect(&mut self, t: &Tree, expected: &str, scopes: &[Scope]) -> Result<()> {
        let got = self.infer(t, scopes)?;
        if let Err(e) = same(t, expected, &got) {
            self.type_error.get_or_insert(e);
        }
        Ok(())
    }

    // Check a build expression in its phase. Crossing a quotation starts a fresh
    // lexical scope; only a splice producer may pop back to the preceding one.
    fn infer(&mut self, t: &Tree, scopes: &[Scope]) -> Result<String> {
        let scope = scopes.last().unwrap();
        let remaining = self.depth + 1 - scopes.len();
        if let Node::Atom(s) = &t.node {
            return match s.as_str() {
                "#t" | "#f" => Ok("Bool".into()),
                s if risp_kernel::word_literal(s).is_some() => Ok("U32".into()),
                s => scope.get(s).cloned().ok_or_else(|| {
                    error(t, Kind::FrontError, format!("unbound build variable {s}"))
                }),
            };
        }
        let (op, xs) = t.form()?;
        let result = match (op, xs) {
            ("unit", []) => "Unit",
            ("symbol", [s]) if identifier(s.atom()?) => "Symbol",
            ("add", [_, _]) | ("is-zero", [_]) | ("symbol-equal", [_, _]) => {
                let ty = if op == "symbol-equal" {
                    "Symbol"
                } else {
                    "U32"
                };
                for x in xs {
                    self.expect(x, ty, scopes)?;
                }
                if op == "add" {
                    "U32"
                } else {
                    "Bool"
                }
            }
            ("if", [c, a, b]) => {
                self.expect(c, "Bool", scopes)?;
                let ty = self.infer(a, scopes)?;
                self.expect(b, &ty, scopes)?;
                return Ok(ty);
            }
            ("glet", [n, ty, init, body]) => {
                check_type(ty, remaining)?;
                self.expect(init, &show(ty), scopes)?;
                let mut local = scopes.to_vec();
                local
                    .last_mut()
                    .unwrap()
                    .insert(binder(n)?.into(), show(ty));
                return self.infer(body, &local);
            }
            ("fold-u32", [count, acc, step]) => {
                let [n, ty, init] = acc.list()? else {
                    return Err(front(acc));
                };
                check_type(ty, remaining)?;
                self.expect(count, "U32", scopes)?;
                self.expect(init, &show(ty), scopes)?;
                let mut local = scopes.to_vec();
                local
                    .last_mut()
                    .unwrap()
                    .insert(binder(n)?.into(), show(ty));
                self.expect(step, &show(ty), &local)?;
                return Ok(show(ty));
            }
            ("lift", [ty, value]) => {
                if !SCALARS.contains(&ty.atom()?) {
                    return Err(front(ty));
                }
                self.expect(value, &show(ty), scopes)?;
                return Ok(code_type(&[], ty));
            }
            ("code", [params, ty, body]) => {
                check_type(ty, remaining - 1)?;
                let (env, args) = parameters(params, remaining - 1)?;
                let mut local = scopes.to_vec();
                local.push(env);
                if remaining == 1 {
                    let body = self.core_template(body, &local)?;
                    let name = self.fresh();
                    self.written.push(definition(&name, params, ty, body));
                } else {
                    self.expect(body, &show(ty), &local)?;
                }
                return Ok(code_type(&args, ty));
            }
            ("splice", [args, ty, producer, actuals @ ..]) if scopes.len() > 1 => {
                self.interface(args, ty, producer, actuals, scopes)?;
                for extra in actuals.iter().skip(args.list()?.len()) {
                    self.infer(extra, scopes)?;
                }
                for (a, ty) in actuals.iter().zip(args.list()?) {
                    self.expect(a, &show(ty), scopes)?;
                }
                return Ok(show(ty));
            }
            _ => return Err(front(t)),
        };
        Ok(result.into())
    }

    fn interface(
        &mut self,
        args: &Tree,
        ty: &Tree,
        producer: &Tree,
        actuals: &[Tree],
        scopes: &[Scope],
    ) -> Result<()> {
        let args = args.list()?;
        let remaining = self.depth + 1 - scopes.len();
        for arg in args {
            check_type(arg, remaining)?
        }
        check_type(ty, remaining)?;
        self.expect(producer, &code_type(args, ty), &scopes[..scopes.len() - 1])?;
        if args.len() != actuals.len() {
            self.type_error
                .get_or_insert_with(|| error(producer, Kind::StaticError, "splice argument count"));
        }
        Ok(())
    }

    fn core_template(&mut self, t: &Tree, scopes: &[Scope]) -> Result<Tree> {
        let Node::List(xs) = &t.node else {
            return Ok(t.clone());
        };
        if let Some(op) = xs.first().and_then(|x| x.atom().ok()) {
            if matches!(op, "quote" | "symbol") {
                return Ok(t.clone());
            }
            if op == "splice" {
                let [_, args, ty, producer, actuals @ ..] = xs.as_slice() else {
                    return Err(front(t));
                };
                self.interface(args, ty, producer, actuals, scopes)?;
                let name = self.fresh();
                self.written
                    .push(forwarding(&name, &name, &owned_params(args.list()?), ty));
                let args = actuals
                    .iter()
                    .map(|a| self.core_template(a, scopes))
                    .collect::<Result<Vec<_>>>()?;
                let mut out = form(&name, args);
                out.start = t.start;
                out.end = t.end;
                return Ok(out);
            }
        }
        Ok(Tree {
            node: Node::List(
                xs.iter()
                    .map(|x| self.core_template(x, scopes))
                    .collect::<Result<_>>()?,
            ),
            ..t.clone()
        })
    }

    fn allocate(
        &mut self,
        src: &Tree,
        kind: &'static str,
        params: Tree,
        result: Tree,
        body: Tree,
    ) -> Value {
        let name = self.fresh();
        let id = self.packages.len();
        self.slots.insert(name.clone(), id);
        self.packages.push(Package {
            origin: crate::Origin::new(&name, kind, src),
            name,
            params,
            result,
            body,
        });
        Value::Package(id)
    }

    fn scalar(&mut self, t: &Tree, env: &Env) -> Result<Tree> {
        match self.eval(t, env)? {
            Value::Scalar(v) => Ok(v),
            _ => Err(front(t)),
        }
    }

    fn eval(&mut self, t: &Tree, env: &Env) -> Result<Value> {
        self.tick(t)?;
        if let Node::Atom(s) = &t.node {
            return Ok(env
                .get(s)
                .cloned()
                .unwrap_or_else(|| Value::Scalar(t.clone())));
        }
        let (op, xs) = t.form()?;
        let scalar = match (op, xs) {
            ("unit", []) | ("symbol", [_]) => t.clone(),
            ("add", [a, b]) => {
                let a: u32 = self.scalar(a, env)?.atom()?.parse().unwrap();
                let b = self.scalar(b, env)?.atom()?.parse().unwrap();
                atom(a.wrapping_add(b).to_string())
            }
            ("is-zero", [a]) => atom(
                if self.scalar(a, env)?.atom()?.parse::<u32>().unwrap() == 0 {
                    "#t"
                } else {
                    "#f"
                },
            ),
            ("symbol-equal", [a, b]) => atom(
                if show(&self.scalar(a, env)?) == show(&self.scalar(b, env)?) {
                    "#t"
                } else {
                    "#f"
                },
            ),
            ("if", [c, a, b]) => {
                let yes = self.scalar(c, env)?.atom()? == "#t";
                return self.eval(if yes { a } else { b }, env);
            }
            ("glet", [n, _, init, body]) => {
                let mut local = env.clone();
                local.insert(n.atom()?.into(), self.eval(init, env)?);
                return self.eval(body, &local);
            }
            ("fold-u32", [count, acc, step]) => {
                let count: u32 = self.scalar(count, env)?.atom()?.parse().unwrap();
                let binding = acc.list()?;
                let mut value = self.eval(&binding[2], env)?;
                let mut local = env.clone();
                for _ in 0..count {
                    local.insert(binding[0].atom()?.into(), value);
                    value = self.eval(step, &local)?;
                }
                return Ok(value);
            }
            ("lift", [ty, x]) => {
                let literal = self.scalar(x, env)?;
                return Ok(self.allocate(t, "lift", list(vec![]), ty.clone(), literal));
            }
            ("code", [params, ty, body]) => {
                let body = self.walk(body, 1, env)?;
                return Ok(self.allocate(t, "template", params.clone(), ty.clone(), body));
            }
            _ if self.slots.contains_key(op) => {
                let args = xs
                    .iter()
                    .map(|x| self.eval(x, env))
                    .collect::<Result<Vec<_>>>()?;
                return self.apply(self.slots[op], args);
            }
            _ => return Err(front(t)),
        };
        Ok(Value::Scalar(scalar))
    }

    fn apply(&mut self, id: usize, args: Vec<Value>) -> Result<Value> {
        if self.call_depth >= 96 {
            return Err(error(&self.packages[id].body, Kind::Limit, "Limit(build)"));
        }
        let package = &self.packages[id];
        let mut local = Env::new();
        for (param, value) in package.params.list()?.iter().zip(args) {
            local.insert(param.list()?[0].atom()?.into(), value);
        }
        let body = package.body.clone();
        self.call_depth += 1;
        let result = self.eval(&body, &local);
        self.call_depth -= 1;
        result
    }

    fn walk(&mut self, t: &Tree, depth: usize, env: &Env) -> Result<Tree> {
        self.tick(t)?;
        let Node::List(xs) = &t.node else {
            return Ok(t.clone());
        };
        let mut out = match t.form().ok() {
            Some(("quote" | "symbol", _)) => Ok(t.clone()),
            Some(("code", [params, ty, body])) => Ok(form(
                "code",
                [params.clone(), ty.clone(), self.walk(body, depth + 1, env)?],
            )),
            Some(("splice", [args, ty, producer, actuals @ ..])) => {
                let mut out = if depth == 1 {
                    let Value::Package(id) = self.eval(producer, env)? else {
                        return Err(front(producer));
                    };
                    vec![atom(self.packages[id].name.clone())]
                } else {
                    vec![
                        atom("splice"),
                        args.clone(),
                        ty.clone(),
                        self.walk(producer, depth - 1, env)?,
                    ]
                };
                for arg in actuals {
                    out.push(self.walk(arg, depth, env)?)
                }
                Ok(list(out))
            }
            _ => Ok(list(
                xs.iter()
                    .map(|x| self.walk(x, depth, env))
                    .collect::<Result<_>>()?,
            )),
        }?;
        out.start = t.start;
        out.end = t.end;
        Ok(out)
    }
}

fn names(t: &Tree, result: &mut BTreeSet<String>) {
    match &t.node {
        Node::Atom(s) => {
            result.insert(s.clone());
        }
        Node::String(_) => {}
        Node::List(xs) => {
            for x in xs {
                names(x, result)
            }
        }
    }
}

pub(crate) struct Image {
    pub residual: Vec<Tree>,
    pub public: Vec<String>,
    pub origins: Vec<crate::Origin>,
}

struct Export<'a> {
    name: &'a str,
    params: Tree,
    result: &'a Tree,
    generator: &'a Tree,
    form: &'a Tree,
}
pub(crate) struct Checked<'a> {
    build: Build,
    items: &'a [Tree],
    exports: Vec<Export<'a>>,
    pub public: Vec<String>,
}
pub(crate) fn check(t: &Tree) -> Result<Checked<'_>> {
    let ("staged", [n, base, exports @ ..]) = t.form()? else {
        return Err(front(t));
    };
    let ("base", items) = base.form()? else {
        return Err(front(base));
    };
    let depth = risp_kernel::word_literal(n.atom()?).ok_or_else(|| front(n))?;
    if depth == 0 || exports.is_empty() {
        return Err(front(t));
    }
    if depth > 128 {
        return Err(error(n, Kind::Limit, "Limit(build)"));
    }
    let mut used = BTreeSet::new();
    names(t, &mut used);
    let mut b = Build {
        depth: depth as usize,
        used,
        serial: 0,
        written: items.to_vec(),
        packages: vec![],
        slots: BTreeMap::new(),
        remaining: 1_000_000,
        call_depth: 0,
        type_error: None,
    };
    let mut public = vec![];
    for item in items {
        if let ("def", [name, ..]) = item.form()? {
            public.push(binder(name)?.to_owned())
        }
    }
    let mut generators = vec![];
    for export in exports {
        let ("emit", [n, args, r, g]) = export.form()? else {
            return Err(front(export));
        };
        let name = binder(n)?;
        let types = args.list()?;
        for ty in types {
            check_type(ty, 0)?
        }
        check_type(r, 0)?;
        let params = owned_params(types);
        b.written.push(forwarding(name, name, &params, r));
        let mut expected = form("Code", [args.clone(), r.clone()]);
        for _ in 1..depth {
            expected = form("Code", [list(vec![]), expected])
        }
        b.expect(g, &show(&expected), &[Scope::new()])?;
        public.push(name.into());
        generators.push(Export {
            name,
            params,
            result: r,
            generator: g,
            form: export,
        });
    }
    // All written bodies, including unreachable quotations and splice arguments,
    // must pass ordinary core typing and borrow checking before the first fold.
    for item in &b.written {
        check_core_names(item)?;
    }
    risp_kernel::prepare_trees(&b.written)?;
    if let Some(e) = b.type_error.take() {
        return Err(e);
    }
    Ok(Checked {
        build: b,
        items,
        exports: generators,
        public,
    })
}

impl Build {
    fn reachable(&self, active: &[usize]) -> BTreeSet<usize> {
        // Edges point backward in allocation order; scan reachable packages once.
        let mut reachable: BTreeSet<usize> = active.iter().copied().collect();
        for (id, p) in self.packages.iter().enumerate().rev() {
            if reachable.contains(&id) {
                let mut refs = BTreeSet::new();
                names(&p.body, &mut refs);
                reachable.extend(refs.iter().filter_map(|s| self.slots.get(s)));
            }
        }
        reachable
    }
}

impl Checked<'_> {
    // The observer borrows each completed stage. Ordinary builds never copy,
    // render or retain intermediate traces.
    fn generate(&mut self, mut observe: impl FnMut(usize, &Self, &[usize])) -> Result<Vec<usize>> {
        let mut active = vec![];
        for e in &self.exports {
            let g = e.generator;
            let Value::Package(id) = self.build.eval(g, &Env::new())? else {
                return Err(front(g));
            };
            active.push(id);
        }
        observe(1, self, &active);
        for stage in 2..=self.build.depth {
            for id in &mut active {
                let Value::Package(next) = self.build.apply(*id, vec![])? else {
                    return Err(front(&self.build.packages[*id].body));
                };
                *id = next;
            }
            observe(stage, self, &active);
        }
        Ok(active)
    }

    pub(crate) fn build(mut self) -> Result<Image> {
        let mut origins = crate::item_origins(self.items)?;
        let active = self.generate(|_, _, _| {})?;
        let Checked {
            build: b,
            items,
            exports,
            public,
        } = self;
        let mut residual = items.to_vec();
        for id in b.reachable(&active) {
            let p = &b.packages[id];
            let mut origin = p.origin.clone();
            slot_origins(&p.body, &b.slots, &mut origin.calls);
            origins.push(origin);
            residual.push(definition(&p.name, &p.params, &p.result, p.body.clone()));
        }
        for (
            Export {
                name,
                params,
                result: r,
                generator: g,
                form: export,
            },
            id,
        ) in exports.into_iter().zip(active)
        {
            let mut origin = crate::Origin::new(name, "export", export);
            origin
                .calls
                .push((b.packages[id].name.clone(), g.start, g.end));
            origins.push(origin);
            residual.push(forwarding(name, &b.packages[id].name, &params, r));
        }
        Ok(Image {
            residual,
            public,
            origins,
        })
    }
}

/// Show closed packages as code, preserving each private slot reference.
/// Only an explicit editor request runs this path. No runtime entry is called.
pub(crate) fn inspect(t: &Tree) -> Result<String> {
    const MAX_TRACE: usize = 255 * 1024;
    let mut report = String::new();
    let mut truncated = false;
    check(t)?.generate(|stage, checked, active| {
        if truncated {
            return;
        }
        let b = &checked.build;
        let mut append = |text: &str| {
            if text.len() > MAX_TRACE - report.len() {
                truncated = true;
                return false;
            }
            report.push_str(text);
            true
        };
        if !append(&format!("Stage {stage}\n")) {
            return;
        }
        for (export, &id) in checked.exports.iter().zip(active) {
            if !append(&format!("  {} → {}\n", export.name, b.packages[id].name)) {
                return;
            }
        }
        for id in b.reachable(active) {
            let p = &b.packages[id];
            if !append(&format!(
                "\n{} · {}\n(code {} {} {})\n",
                p.name,
                p.origin.kind,
                show(&p.params),
                show(&p.result),
                show(&p.body)
            )) {
                return;
            }
        }
        append("\n");
    })?;
    if truncated {
        report.push_str("\n… Stage trace truncated.\n");
    }
    Ok(report)
}

fn slot_origins(t: &Tree, slots: &BTreeMap<String, usize>, out: &mut Vec<(String, usize, usize)>) {
    if let Ok((head, _)) = t.form() {
        if matches!(head, "quote" | "symbol") {
            return;
        }
        if slots.contains_key(head) {
            out.push((head.into(), t.start, t.end))
        }
    }
    if let Node::List(xs) = &t.node {
        for x in xs {
            slot_origins(x, slots, out)
        }
    }
}

// Staging keywords are reserved in the envelope. A quoted symbol has no binder.
fn check_core_names(t: &Tree) -> Result<()> {
    match &t.node {
        Node::Atom(s)
            if matches!(
                s.as_str(),
                "staged"
                    | "base"
                    | "emit"
                    | "Code"
                    | "code"
                    | "splice"
                    | "lift"
                    | "glet"
                    | "fold-u32"
            ) =>
        {
            Err(error(
                t,
                Kind::FrontError,
                "staging keyword outside its phase or grammar position",
            ))
        }
        Node::List(xs) if !matches!(t.form(), Ok(("quote" | "symbol", _))) => {
            for x in xs {
                check_core_names(x)?
            }
            Ok(())
        }
        _ => Ok(()),
    }
}

#[cfg(test)]
mod inspection {
    use super::*;

    fn trace(source: &str) -> Result<String> {
        inspect(&risp_kernel::read(source)?[0])
    }

    #[test]
    fn a_single_stage_shows_the_same_hygienic_slots_as_the_residual_program() {
        let source = include_str!("../../examples/generated-inc.risp");
        let report = trace(source).unwrap();
        let ready = crate::prepare(source).unwrap();
        let slot = |kind| {
            &ready
                .origins()
                .iter()
                .find(|o| o.kind == kind)
                .unwrap()
                .name
        };
        assert!(report.starts_with("Stage 1\n"), "{report}");
        assert!(report.contains(&format!("inc → {}", slot("template"))));
        assert!(report.contains("(code () U32 1)"));
        let body = format!("(add x ({}))", slot("lift"));
        assert!(report.contains(&body) && ready.residual().contains(&body));
        assert!(!report.contains("(splice") && !report.contains("theorem"));
    }

    #[test]
    fn every_stage_includes_active_exports_and_only_reachable_packages() {
        let source = "(staged 2 (base)
            (emit next () U32 (code () (Code () U32)
                (glet unused (Code () U32) (lift U32 9876)
                    (code () U32 (splice () U32 (lift U32 (add 2 3)))))))
            (emit zero () U32 (code () (Code () U32) (lift U32 0))))";
        let report = trace(source).unwrap();
        let (first, last) = report.split_once("Stage 2\n").unwrap();
        for step in [first, last] {
            assert!(step.contains("next →") && step.contains("zero →"), "{step}");
        }
        assert!(first.contains("(splice () U32 (lift U32 (add 2 3)))"));
        assert!(last.contains("(code () U32 5)") && last.contains("(code () U32 0)"));
        assert!(!last.contains("9876") && !last.contains("splice"));
    }

    #[test]
    fn an_invalid_generator_fails_before_showing_any_packages() {
        let bad = "(staged 1 (base) (emit f () U32 (lift U32 #f)))";
        assert_eq!(trace(bad).unwrap_err().kind, Kind::StaticError);
    }

    #[test]
    fn an_oversized_trace_ends_with_a_notice_at_a_package_boundary() {
        let literal = "雪".repeat(90_000);
        let source =
            format!(r#"(staged 1 (base) (emit text () String (code () String "{literal}")))"#);
        let report = trace(&source).unwrap();
        assert!(report.len() < 256 * 1024);
        assert!(report.contains("trace truncated") && !report.contains("雪"));
    }
}
