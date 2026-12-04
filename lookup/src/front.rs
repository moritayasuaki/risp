//! Source reader, compilation-unit linker and checker for the typed lookup profile.
use crate::model::{valid_symbol, Expr, Func, Program, Ty, Variant};
use std::collections::{BTreeMap, BTreeSet};

type Res<T> = Result<T, String>;

fn front(msg: impl std::fmt::Display) -> String { format!("FrontError: {}", msg) }
fn stat(msg: impl std::fmt::Display) -> String { format!("StaticError: {}", msg) }

fn is_reserved(s: &str) -> bool {
    matches!(s, "module" | "import" | "export" | "variant" | "make" | "case"
        | "def" | "view" | "Copy" | "Unit" | "Bool" | "U32" | "Symbol" | "Datum" | "Pair" | "Fn"
        | "mut" | "shared" | "unique" | "via" | "ref" | "ref-mut" | "project" | "field"
        | "if" | "begin" | "let" | "let-mut" | "borrow" | "assign-root" | "replace-place" | "write-ref"
        | "touch" | "drop" | "share" | "reborrow" | "unit" | "symbol" | "quote" | "cons" | "pair"
        | "bool->datum" | "u32->datum" | "symbol->datum" | "add" | "is-zero" | "symbol-equal"
        | "lambda" | "invoke" | "load" | "fn-val" | "inst" | "match-datum" | "match-ref"
        | "nil" | "bool" | "num" | "sym")
}

#[derive(Debug)]
enum Node { Atom(String), List(Vec<Node>) }

impl Node {
    fn atom(&self) -> Res<&str> {
        match self { Self::Atom(s) => Ok(s), _ => Err(front("expected an atom")) }
    }
    fn list(&self) -> Res<&[Node]> {
        match self { Self::List(xs) => Ok(xs), _ => Err(front("expected a list")) }
    }
    fn ident(&self) -> Res<&str> {
        let s = self.atom()?;
        if valid_symbol(s) { Ok(s) } else { Err(front(format!("expected an identifier, got {}", s))) }
    }
    fn name(&self) -> Res<&str> {
        let s = self.ident()?;
        if is_reserved(s) { Err(front(format!("reserved name {}", s))) } else { Ok(s) }
    }
}

fn read(source: &str) -> Res<Node> {
    if !source.is_ascii() { return Err("ReadError: source must be ASCII".into()); }
    let bytes = source.as_bytes();
    let mut stack: Vec<Vec<Node>> = vec![Vec::new()];
    let mut pos = 0;
    while pos < bytes.len() {
        match bytes[pos] {
            b';' => {
                while pos < bytes.len() && bytes[pos] != b'\n' { pos += 1; }
            }
            b' ' | b'\t' | b'\r' | b'\n' => pos += 1,
            b'(' => {
                if stack.len() > 128 { return Err("Limit(front): source nesting".into()); }
                stack.push(Vec::new());
                pos += 1;
            }
            b')' => {
                if stack.len() == 1 { return Err("ReadError: unexpected ')'".into()); }
                let children = stack.pop().unwrap();
                stack.last_mut().unwrap().push(Node::List(children));
                pos += 1;
            }
            _ => {
                let start = pos;
                while pos < bytes.len()
                    && !matches!(bytes[pos], b' ' | b'\t' | b'\r' | b'\n' | b'(' | b')' | b';')
                { pos += 1; }
                let token = &source[start..pos];
                if token.bytes().all(|c| c.is_ascii_digit()) {
                    token.parse::<u32>().map_err(|_| format!("ReadError: word out of range {}", token))?;
                } else if !valid_symbol(token) && !matches!(token, "#t" | "#f") {
                    return Err(format!("ReadError: invalid token {}", token));
                }
                stack.last_mut().unwrap().push(Node::Atom(token.into()));
            }
        }
    }
    if stack.len() != 1 { return Err("ReadError: unclosed list".into()); }
    let mut roots = stack.pop().unwrap();
    if roots.len() != 1 { return Err(front("each file must contain exactly one module")); }
    Ok(roots.pop().unwrap())
}

#[derive(Clone, Copy)]
enum Item { Type(usize), Function(usize) }

struct Unit {
    name: String,
    imports: Vec<(String, Vec<String>)>,
    exports: BTreeSet<String>,
    locals: BTreeMap<String, Item>,
    visible: BTreeMap<String, Item>,
}

struct Decl<'a> { unit: usize, name: String, fields: &'a [Node] }

struct Sig { params: Vec<(String, Ty)>, ret: Ty }

fn check_len<T>(xs: &[T], n: usize, label: &str) -> Res<()> {
    if xs.len() == n { Ok(()) } else { Err(front(format!("malformed {}", label))) }
}

fn new_names(xs: &[Node]) -> Res<Vec<String>> {
    let mut seen = BTreeSet::new();
    let mut names = Vec::new();
    for x in xs {
        let s = x.name()?;
        if !seen.insert(s) { return Err(front(format!("duplicate name {}", s))); }
        names.push(s.to_owned());
    }
    Ok(names)
}

fn collect<'a>(tree: &'a Node, idx: usize, types: &mut Vec<Decl<'a>>, funcs: &mut Vec<Decl<'a>>) -> Res<Unit> {
    let xs = tree.list()?;
    if xs.len() < 2 || xs[0].atom()? != "module" { return Err(front("expected (module name ...)")); }
    let mut unit = Unit {
        name: xs[1].name()?.to_owned(), imports: Vec::new(), locals: BTreeMap::new(),
        exports: BTreeSet::new(), visible: BTreeMap::new(),
    };
    let mut has_export = false;
    for form in &xs[2..] {
        let fields = form.list()?;
        let head = fields.first().ok_or_else(|| front("empty module item"))?.atom()?;
        match head {
            "import" => {
                if fields.len() < 3 { return Err(front("an import must select at least one name")); }
                let target = fields[1].name()?.to_owned();
                unit.imports.push((target, new_names(&fields[2..])?));
            }
            "export" => {
                if has_export { return Err(front("duplicate export list")); }
                has_export = true;
                unit.exports = new_names(&fields[1..])?.into_iter().collect();
            }
            "def" | "variant" => {
                if head == "def" { check_len(fields, 6, "definition")?; }
                if head == "variant" && fields.len() < 3 { return Err(front("variant requires a constructor")); }
                let name = fields[1].name()?.to_owned();
                let decl = Decl { unit: idx, name: name.clone(), fields };
                let item = if head == "variant" {
                    let id = types.len();
                    types.push(decl);
                    Item::Type(id)
                } else {
                    let id = funcs.len();
                    funcs.push(decl);
                    Item::Function(id)
                };
                if unit.locals.insert(name.clone(), item).is_some() {
                    return Err(front(format!("duplicate local declaration {}", name)));
                }
            }
            _ => return Err(front(format!("unsupported module item {}", head))),
        }
    }
    if !has_export { return Err(front("each module needs an explicit export list")); }
    for name in &unit.exports {
        if !unit.locals.contains_key(name) { return Err(front(format!("cannot export undeclared local {}", name))); }
    }
    Ok(unit)
}

fn link(units: &mut [Unit]) -> Res<()> {
    let mut by_name = BTreeMap::new();
    for (i, unit) in units.iter().enumerate() {
        if by_name.insert(unit.name.clone(), i).is_some() {
            return Err(front(format!("duplicate module {}", unit.name)));
        }
    }
    let mut dependants = vec![Vec::new(); units.len()];
    let mut remaining = vec![0usize; units.len()];
    for i in 0..units.len() {
        let mut scope = units[i].locals.clone();
        let mut imported = BTreeSet::new();
        for (target, names) in &units[i].imports {
            let &j = by_name.get(target).ok_or_else(|| front(format!("unknown module {}", target)))?;
            if imported.insert(j) {
                dependants[j].push(i);
                remaining[i] += 1;
            }
            for name in names {
                if !units[j].exports.contains(name) {
                    return Err(front(format!("{} does not export {}", target, name)));
                }
                if scope.insert(name.clone(), units[j].locals[name]).is_some() {
                    return Err(front(format!("ambiguous imported name {} in {}", name, units[i].name)));
                }
            }
        }
        units[i].visible = scope;
    }
    let mut ready: Vec<_> = (0..units.len()).filter(|&i| remaining[i] == 0).collect();
    let mut visited = 0;
    while let Some(i) = ready.pop() {
        visited += 1;
        for &j in &dependants[i] {
            remaining[j] -= 1;
            if remaining[j] == 0 { ready.push(j); }
        }
    }
    if visited != units.len() { return Err(front("cyclic imports")); }
    Ok(())
}

fn scalar(name: &str) -> Option<Ty> {
    match name { "U32" => Some(Ty::Word), "Bool" => Some(Ty::Bool), "Symbol" => Some(Ty::Symbol), _ => None }
}

fn resolve_ty(node: &Node, unit: &Unit) -> Res<Ty> {
    let name = node.ident()?;
    if let Some(t) = scalar(name) { return Ok(t); }
    if name == "Datum" { return Ok(Ty::Datum); }
    match unit.visible.get(name) {
        Some(Item::Type(i)) => Ok(Ty::Variant(*i)),
        _ => Err(front(format!("unknown type {} in {}", name, unit.name))),
    }
}

fn variant(decl: &Decl, unit: &Unit) -> Res<Variant> {
    let mut ctors = Vec::new();
    let mut names = BTreeSet::new();
    for row in &decl.fields[2..] {
        let xs = row.list()?;
        if xs.is_empty() || xs.len() > 2 { return Err(front("constructor must have zero or one payload")); }
        let tag = xs[0].name()?;
        if !names.insert(tag) { return Err(front(format!("duplicate constructor {}", tag))); }
        let payload = if xs.len() == 2 {
            let ty = resolve_ty(&xs[1], unit)?;
            if !matches!(ty, Ty::Word | Ty::Bool | Ty::Symbol) {
                return Err(stat("constructor payload must be U32, Bool, or Symbol"));
            }
            Some(ty)
        } else { None };
        ctors.push((tag.to_owned(), payload));
    }
    Ok(Variant { name: decl.name.clone(), ctors })
}

fn signature(decl: &Decl, unit: &Unit) -> Res<Sig> {
    if !decl.fields[2].list()?.is_empty() { return Err(front("profile functions must be monomorphic")); }
    let mut params = Vec::new();
    let mut names = BTreeSet::new();
    for param in decl.fields[3].list()? {
        let pair = param.list()?;
        check_len(pair, 2, "parameter")?;
        let name = pair[0].name()?;
        if !names.insert(name) { return Err(front(format!("duplicate parameter {}", name))); }
        params.push((name.into(), resolve_ty(&pair[1], unit)?));
    }
    Ok(Sig { params, ret: resolve_ty(&decl.fields[4], unit)? })
}

#[derive(Clone)]
struct Local { name: String, ty: Ty, available: bool }

fn expect(actual: &Ty, expected: &Ty) -> Res<()> {
    if actual == expected { Ok(()) } else { Err(stat(format!("expected {:?}, got {:?}", expected, actual))) }
}

fn join(available: &mut [Local], branch: &[Local]) {
    for (slot, end) in available.iter_mut().zip(branch) { slot.available &= end.available; }
}

struct Checker<'a> { unit: &'a Unit, variants: &'a [Variant], sigs: &'a [Sig] }

impl Checker<'_> {
    fn checked(&self, node: &Node, expected: &Ty, env: &mut [Local]) -> Res<Expr> {
        let (ir, actual) = self.expr(node, env)?;
        expect(&actual, expected)?;
        Ok(ir)
    }
    fn variant_id(&self, node: &Node) -> Res<usize> {
        match resolve_ty(node, self.unit)? {
            Ty::Variant(id) => Ok(id),
            _ => Err(stat("expected a nominal variant type")),
        }
    }

    fn expr(&self, node: &Node, env: &mut [Local]) -> Res<(Expr, Ty)> {
        if let Node::Atom(s) = node {
            if let Ok(n) = s.parse::<u32>() { return Ok((Expr::Word(n), Ty::Word)); }
            if s == "#t" || s == "#f" { return Ok((Expr::Bool(s == "#t"), Ty::Bool)); }
            let i = env.iter().rposition(|l| l.name == *s)
                .ok_or_else(|| front(format!("unbound variable {}", s)))?;
            if !env[i].available { return Err(stat(format!("use after move: {}", s))); }
            if env[i].ty == Ty::Datum { env[i].available = false; }
            return Ok((Expr::Var(i), env[i].ty.clone()));
        }
        let xs = node.list()?;
        let op = xs.first().ok_or_else(|| front("empty expression"))?.atom()?;
        match op {
            "symbol" => {
                check_len(xs, 2, op)?;
                Ok((Expr::Sym(xs[1].ident()?.into()), Ty::Symbol))
            }
            "symbol-equal" => {
                check_len(xs, 3, op)?;
                let lhs = self.checked(&xs[1], &Ty::Symbol, env)?;
                let rhs = self.checked(&xs[2], &Ty::Symbol, env)?;
                Ok((Expr::SymEq(Box::new(lhs), Box::new(rhs)), Ty::Bool))
            }
            "if" => {
                check_len(xs, 4, op)?;
                let cond = self.checked(&xs[1], &Ty::Bool, env)?;
                let mut left = env.to_vec();
                let (yes, result_ty) = self.expr(&xs[2], &mut left)?;
                let no = self.checked(&xs[3], &result_ty, env)?;
                join(env, &left);
                Ok((Expr::If(Box::new(cond), Box::new(yes), Box::new(no)), result_ty))
            }
            "make" => {
                if xs.len() < 3 { return Err(front("make requires a type and constructor")); }
                let id = self.variant_id(&xs[1])?;
                let tag = xs[2].name()?;
                let (idx, (_, ty)) = self.variants[id].ctors.iter().enumerate()
                    .find(|(_, (s,_))| s == tag)
                    .ok_or_else(|| front(format!("unknown constructor {}", tag)))?;
                let arity = if ty.is_some() { 4 } else { 3 };
                if xs.len() != arity { return Err(stat("constructor arity mismatch")); }
                let value = match ty {
                    Some(t) => Some(Box::new(self.checked(&xs[3], t, env)?)), None => None,
                };
                Ok((Expr::Make(id, idx, value), Ty::Variant(id)))
            }
            "case" | "match-datum" => self.match_expr(xs, op == "case", env),
            _ => {
                let id = match self.unit.visible.get(op) {
                    Some(Item::Function(f)) => *f,
                    _ => return Err(front(format!("unresolved or unsupported function {}", op))),
                };
                let sig = &self.sigs[id];
                if xs.len()-1 != sig.params.len() { return Err(stat(format!("wrong arity for {}", op))); }
                let mut args = Vec::new();
                for (arg, (_, ty)) in xs[1..].iter().zip(&sig.params) {
                    args.push(self.checked(arg, ty, env)?);
                }
                Ok((Expr::Call(id, args), sig.ret.clone()))
            }
        }
    }

    fn match_expr(&self, xs: &[Node], nominal: bool, env: &mut [Local]) -> Res<(Expr, Ty)> {
        let (scrutinee, rows, patterns);
        if nominal {
            if xs.len() < 3 { return Err(front("case requires a variant type and scrutinee")); }
            let id = self.variant_id(&xs[1])?;
            scrutinee = self.checked(&xs[2], &Ty::Variant(id), env)?;
            rows = &xs[3..];
            patterns = self.variants[id].ctors.iter().map(|(tag, payload)|
                (tag.as_str(), payload.iter().cloned().collect::<Vec<Ty>>())).collect::<Vec<_>>();
        } else {
            if xs.len() < 2 { return Err(front("match-datum requires a scrutinee")); }
            scrutinee = self.checked(&xs[1], &Ty::Datum, env)?;
            rows = &xs[2..];
            patterns = vec![("nil",vec![]), ("bool",vec![Ty::Bool]), ("num",vec![Ty::Word]),
                            ("sym",vec![Ty::Symbol]), ("cons",vec![Ty::Datum,Ty::Datum])];
        }
        if rows.len() != patterns.len() {
            return Err(if nominal { stat("non-exhaustive or duplicate variant case arms") }
                       else { front("match-datum requires all five arms") });
        }
        let mut result_ty = None;
        let mut arms = Vec::new();
        let initial = env.to_vec();
        for (row, (tag, types)) in rows.iter().zip(patterns) {
            let fields = row.list()?;
            let short = !nominal && tag == "nil";
            check_len(fields, if short { 2 } else { 3 }, "match arm")?;
            if fields[0].atom()? != tag {
                return Err(if nominal { stat(format!("expected case arm {}", tag)) }
                           else { front(format!("expected datum arm {}", tag)) });
            }
            let names = if short { Vec::new() } else { new_names(fields[1].list()?)? };
            if names.len() != types.len() { return Err(front(format!("wrong binder count for arm {}", tag))); }
            let mut branch = initial.clone();
            for (name, ty) in names.into_iter().zip(types) {
                branch.push(Local { name, ty, available: true });
            }
            let (body, ty) = self.expr(fields.last().unwrap(), &mut branch)?;
            if let Some(ref expected) = result_ty { expect(&ty, expected)?; }
            else { result_ty = Some(ty); }
            arms.push(body);
            join(env, &branch);
        }
        let value = Box::new(scrutinee);
        let ir = if nominal { Expr::Case(value, arms) } else { Expr::DatumCase(value, arms) };
        Ok((ir, result_ty.ok_or_else(|| front("match without arms"))?))
    }
}

pub fn prepare(sources: &[String]) -> Result<Program, String> {
    if sources.is_empty() { return Err(front("at least one module is required")); }
    let trees = sources.iter().map(|s| read(s)).collect::<Res<Vec<_>>>()?;
    let mut types = Vec::new();
    let mut decls = Vec::new();
    let mut units = Vec::new();
    for (i, tree) in trees.iter().enumerate() {
        units.push(collect(tree, i, &mut types, &mut decls)?);
    }
    link(&mut units)?;
    let variants = types.iter().map(|d| variant(d, &units[d.unit])).collect::<Res<Vec<_>>>()?;
    let sigs = decls.iter().map(|d| signature(d, &units[d.unit])).collect::<Res<Vec<_>>>()?;
    let mut funcs = Vec::new();
    let mut public = BTreeMap::new();
    for (i, d) in decls.iter().enumerate() {
        let unit = &units[d.unit];
        let sig = &sigs[i];
        let checker = Checker { unit, variants: &variants, sigs: &sigs };
        let mut env = sig.params.iter().map(|(name, ty)| Local {
            name: name.clone(), ty: ty.clone(), available: true,
        }).collect::<Vec<_>>();
        let body = checker.checked(&d.fields[5], &sig.ret, &mut env)
            .map_err(|error| format!("{} (in {}.{})", error, unit.name, d.name))?;
        if unit.exports.contains(&d.name) { public.insert((unit.name.clone(), d.name.clone()), i); }
        funcs.push(Func { unit: unit.name.clone(), name: d.name.clone(), params: sig.params.clone(),
            ret: sig.ret.clone(), body });
    }
    Ok(Program { variants, funcs, public })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn verdict(source: &str) -> Result<(), String> {
        prepare(&[source.to_owned()]).map(|_| ())
    }

    #[test]
    fn branch_join_respects_moves_and_each_arm_can_consume_the_same_owner() {
        let unit = "(module m (export f)
            (def ignore () ((x Datum)) U32 0)
            (def next () ((n U32) (x Datum)) U32 n)
            (def f () ((b Bool) (x Datum)) U32 BODY))";
        assert!(verdict(&unit.replace("BODY", "(if b (ignore x) (ignore x))")).is_ok());
        let after_branch = "(next (if b (ignore x) 7) x)";
        let error = verdict(&unit.replace("BODY", after_branch)).unwrap_err();
        assert!(error.starts_with("StaticError:"), "{}", error);
    }

    #[test]
    fn local_type_spelling_cannot_substitute_for_another_modules_nominal_type() {
        let left = "(module left (export get)
            (variant Local (Here))
            (def get () () Local (make Local Here)))";
        let right = "(module right (import left get) (export main)
            (variant Local (Here))
            (def main () () U32 (case Local (get) (Here () 0))))";
        let error = prepare(&[left.into(), right.into()]).err().unwrap();
        assert!(error.starts_with("StaticError:"), "{}", error);
    }

    #[test]
    fn lexer_checks_maximum_word_and_the_full_comment() {
        assert!(read(";?!\n(module m (export) (def x () () U32 4294967295))").is_ok());
        assert!(read("(module m (export) (def x () () U32 4294967296))")
            .unwrap_err().starts_with("ReadError:"));
        assert!(read("(module m (export) (def x () () Symbol (symbol hello?)))")
            .unwrap_err().starts_with("ReadError:"));
    }
}
