//! The §9 compile-only image. All lowering decisions use written declarations,
//! resolved bindings and phase structure. The source typing verdict is separate.
use crate::{host_method, rust_string, PRELUDE};
use risp_kernel::{identifier, read, Error, Kind, Node, Result, Tree};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Write;

type Names = BTreeMap<String, String>;

fn bad(t: &Tree, why: &str) -> Error {
    Error {
        kind: Kind::FrontError,
        offset: t.start,
        message: why.into(),
    }
}
fn atom(s: impl Into<String>) -> Tree {
    Tree {
        start: 0,
        end: 0,
        node: Node::Atom(s.into()),
    }
}
fn list(xs: Vec<Tree>) -> Tree {
    Tree {
        start: 0,
        end: 0,
        node: Node::List(xs),
    }
}
fn core_type(t: &Tree, env: &Names) -> Result<String> {
    if let Node::Atom(s) = &t.node {
        return Ok(match s.as_str() {
            "Unit" => "()",
            "U32" => "u32",
            "I64" => "i64",
            "F64" => "f64",
            "Date" => "numbers::Date",
            "Bool" => "bool",
            "Symbol" => "Sym",
            "String" => "String",
            "Bytes" => "Vec<u8>",
            "Json" => "formats::Json",
            "Datum" => "Dat",
            _ => env.get(s).ok_or_else(|| bad(t, "unknown type parameter"))?,
        }
        .into());
    }
    match t.form()? {
        ("Pair", [a, b]) => Ok(format!("({}, {})", core_type(a, env)?, core_type(b, env)?)),
        ("Result", [elem]) => Ok(format!("Result<{}, String>", core_type(elem, env)?)),
        ("List", [elem]) => Ok(format!("Vec<{}>", core_type(elem, env)?)),
        ("Map", [elem]) => Ok(format!(
            "std::collections::BTreeMap<String, {}>",
            core_type(elem, env)?
        )),
        ("Fn", [ps, r]) => Ok(format!(
            "fn({}) -> {}",
            types(ps.list()?, env)?.join(", "),
            core_type(r, env)?
        )),
        ("Code", [ps, r]) => Ok(format!(
            "fn({}) -> {}",
            tuple(&types(ps.list()?, env)?),
            core_type(r, env)?
        )),
        _ => Err(bad(t, "malformed type in comparison image")),
    }
}
fn types(ts: &[Tree], env: &Names) -> Result<Vec<String>> {
    ts.iter().map(|t| core_type(t, env)).collect()
}
fn tuple(ts: &[String]) -> String {
    match ts {
        [] => "()".into(),
        [t] => format!("({},)", t),
        _ => format!("({})", ts.join(", ")),
    }
}
fn datum(t: &Tree) -> Result<String> {
    Ok(match &t.node {
        Node::String(_) => return Err(bad(t, "a string is not a datum")),
        Node::List(xs) => {
            let mut tail = "Dat::Nil".to_string();
            for x in xs.iter().rev() {
                tail = format!("make_cons({}, {})", datum(x)?, tail);
            }
            tail
        }
        Node::Atom(s) => match s.as_str() {
            "#t" => "Dat::Bool(true)".into(),
            "#f" => "Dat::Bool(false)".into(),
            v => {
                if risp_kernel::numeric_literal(v).is_some() {
                    return Err(bad(t, "expected a U32 datum"));
                }
                if let Some(n) = risp_kernel::word_literal(v) {
                    format!("Dat::Num({}u32)", n)
                } else if identifier(v) {
                    format!("Dat::Sym(Sym({:?}))", v)
                } else {
                    return Err(bad(t, "invalid datum"));
                }
            }
        },
    })
}
fn params(ps: &Tree) -> Result<Vec<(&str, &Tree, &str)>> {
    ps.list()?
        .iter()
        .map(|p| match p.list()? {
            [n, t] => Ok((n.atom()?, t, "")),
            [m, n, t] if matches!(m.atom()?, "mut" | "shared") => Ok((n.atom()?, t, m.atom()?)),
            _ => Err(bad(p, "malformed parameter")),
        })
        .collect()
}
#[derive(Clone)]
struct Header {
    target: String,
    generics: Vec<(String, bool)>,
    args: Vec<Tree>,
    result: Tree,
    view: Option<bool>,
}
#[derive(Clone, Default)]
struct Scope {
    locals: Names,
    ts: Names,
    // Rust binding names whose values cannot cross a source lambda boundary.
    frame_only: BTreeSet<String>,
}
fn mentions_parameter(t: &Tree, vars: &Names) -> bool {
    match &t.node {
        Node::Atom(n) => vars.contains_key(n),
        Node::List(xs) => xs.iter().any(|x| mentions_parameter(x, vars)),
        Node::String(_) => false,
    }
}
struct Image {
    globals: BTreeMap<String, Header>,
    serial: usize,
    out: String,
    host_io: bool,
    scripts: bool,
    lambda_uses: Option<BTreeSet<String>>,
}
impl Image {
    fn fresh(&mut self, prefix: &str) -> String {
        let i = self.serial;
        self.serial += 1;
        format!("{}{}", prefix, i)
    }
    fn local(&mut self, env: &mut Scope, n: &Tree) -> Result<String> {
        let s = n.atom()?;
        if !identifier(s) {
            return Err(bad(n, "invalid local name"));
        }
        let v = self.fresh("x");
        env.locals.insert(s.into(), v.clone());
        Ok(v)
    }
    fn register(&mut self, t: &Tree) -> Result<()> {
        let (op, args) = t.form()?;
        let (name, gen, ps, result, view) = match (op, args) {
            ("def", [name, g, ps, r, _]) => {
                let gs = g
                    .list()?
                    .iter()
                    .map(|d| match d.list()? {
                        [n] => Ok((n.atom()?.into(), false)),
                        [n, b] if b.atom()? == "Copy" => Ok((n.atom()?.into(), true)),
                        _ => Err(bad(d, "invalid generic binder")),
                    })
                    .collect::<Result<Vec<_>>>()?;
                (
                    name,
                    gs,
                    params(ps)?.into_iter().map(|(_, t, _)| t.clone()).collect(),
                    r.clone(),
                    None,
                )
            }
            ("view", [name, _, ps, r, _]) => {
                let formal = ps
                    .list()?
                    .first()
                    .ok_or_else(|| bad(ps, "missing view parameter"))?
                    .list()?;
                let [_, input] = formal else {
                    return Err(bad(ps, "invalid view parameter"));
                };
                let (m, [_, ty]) = input.form()? else {
                    return Err(bad(input, "invalid view input"));
                };
                let (_, [_, output]) = r.form()? else {
                    return Err(bad(r, "invalid view result"));
                };
                (
                    name,
                    vec![],
                    vec![ty.clone()],
                    output.clone(),
                    Some(m == "ref-mut"),
                )
            }
            ("emit", [name, ps, r, _]) => (name, vec![], ps.list()?.to_vec(), r.clone(), None),
            _ => return Err(bad(t, "malformed comparison item")),
        };
        let h = Header {
            target: self.fresh(if view.is_some() { "v" } else { "g" }),
            generics: gen,
            args: ps,
            result,
            view,
        };
        if self.globals.insert(name.atom()?.into(), h).is_some() {
            return Err(bad(name, "duplicate global"));
        }
        Ok(())
    }
    fn header(&self, name: &Tree) -> Result<&Header> {
        self.globals
            .get(name.atom()?)
            .ok_or_else(|| bad(name, "unresolved global"))
    }
    fn item(&mut self, t: &Tree) -> Result<()> {
        let (op, args) = t.form()?;
        let h = self.header(&args[0])?.clone();
        let mut env = Scope::default();
        if op == "view" {
            let unique = h.view.unwrap();
            let r = self.fresh("x");
            env.locals.insert(
                args[2].list()?[0].list()?[0].atom()?.into(),
                format!("(*{})", r),
            );
            let lifetime = self.fresh("p");
            let input = if unique { "mut " } else { "" };
            let output = if args[3].form()?.0 == "ref-mut" {
                "mut "
            } else {
                ""
            };
            let body = self.view_body(&args[4], env, output)?;
            writeln!(
                self.out,
                "fn {}<'{}>({}: &'{} {}{}) -> &'{} {}{} {{ {} }}",
                h.target,
                lifetime,
                r,
                lifetime,
                input,
                core_type(&h.args[0], &Names::new())?,
                lifetime,
                output,
                core_type(&h.result, &Names::new())?,
                body
            )
            .unwrap();
        } else {
            let mut bounds = vec![];
            for (n, c) in &h.generics {
                let rust = self.fresh("T");
                env.ts.insert(n.clone(), rust.clone());
                bounds.push(format!(
                    "{}{}",
                    rust,
                    if *c {
                        ": Copy"
                    } else if self.scripts {
                        ": Clone"
                    } else {
                        ""
                    }
                ));
            }
            let generic = if bounds.is_empty() {
                String::new()
            } else {
                format!("<{}>", bounds.join(", "))
            };
            let ps = self.parameters(&args[2], &mut env)?;
            let body = self.expr(&args[4], &env, 0)?;
            writeln!(
                self.out,
                "fn {}{}({}) -> {} {{ {} }}",
                h.target,
                generic,
                ps,
                core_type(&h.result, &env.ts)?,
                body
            )
            .unwrap();
        }
        Ok(())
    }
    fn parameters(&mut self, ps: &Tree, env: &mut Scope) -> Result<String> {
        let mut out = vec![];
        for (n, t, m) in params(ps)? {
            let rust = self.local(env, &atom(n))?;
            if !m.is_empty() || mentions_parameter(t, &env.ts) {
                env.frame_only.insert(rust.clone());
            }
            out.push(format!(
                "{}{}: {}{}",
                if m == "mut" { "mut " } else { "" },
                rust,
                if m == "shared" { "&" } else { "" },
                core_type(t, &env.ts)?
            ));
        }
        Ok(out.join(", "))
    }
    fn view_body(&mut self, t: &Tree, mut env: Scope, output: &str) -> Result<String> {
        match t.form()? {
            ("project", [n, indices @ ..]) => {
                let mut p = self.expr(n, &env, 0)?;
                for f in indices {
                    let i = f.atom()?;
                    if !matches!(i, "0" | "1") {
                        return Err(bad(f, "field index"));
                    }
                    write!(p, ".{i}").unwrap();
                }
                Ok(format!("&{}{}", output, p))
            }
            (op @ ("let" | "let-mut"), [n, ty, init, next]) => {
                let value = self.expr(init, &env, 0)?;
                let name = self.local(&mut env, n)?;
                let t = core_type(ty, &env.ts)?;
                let next = self.view_body(next, env, output)?;
                Ok(format!(
                    "let {}{}: {} = {}; {}",
                    if op == "let-mut" { "mut " } else { "" },
                    name,
                    t,
                    value,
                    next
                ))
            }
            _ => Err(bad(t, "invalid view body")),
        }
    }
    fn exprs(&mut self, xs: &[Tree], env: &Scope, d: usize) -> Result<String> {
        xs.iter()
            .map(|x| self.expr(x, env, d))
            .collect::<Result<Vec<_>>>()
            .map(|x| x.join(", "))
    }
    fn expr(&mut self, t: &Tree, env: &Scope, d: usize) -> Result<String> {
        if let Node::String(s) = &t.node {
            if d > 0 {
                return Err(bad(t, "string literal outside the runtime stage"));
            }
            return Ok(format!("String::from({})", rust_string(s)));
        }
        if let Node::Atom(s) = &t.node {
            return match s.as_str() {
                "#t" => Ok("true".into()),
                "#f" => Ok("false".into()),
                s => {
                    if let Some((_, v)) = risp_kernel::numeric_literal(s) {
                        if d > 0 {
                            return Err(bad(t, "numeric literal outside the runtime stage"));
                        }
                        crate::constant(&v)
                    } else if let Some(n) = risp_kernel::word_literal(s) {
                        Ok(format!("{}u32", n))
                    } else {
                        let local = env
                            .locals
                            .get(s)
                            .ok_or_else(|| bad(t, "unbound local at this phase"))?;
                        if let Some(used) = &mut self.lambda_uses {
                            used.insert(local.clone());
                        }
                        Ok(local.clone())
                    }
                }
            };
        }
        let Some((head, args)) = t.list()?.split_first() else {
            return Err(bad(t, "empty application"));
        };
        if let Node::List(_) = head.node {
            let ("inst", [name, ts @ ..]) = head.form()? else {
                return Err(bad(head, "invalid call head"));
            };
            let f = self.header(name)?.target.clone();
            return Ok(format!(
                "{}::<{}>({})",
                f,
                types(ts, &env.ts)?.join(", "),
                self.exprs(args, env, d)?
            ));
        }
        let op = head.atom()?;
        Ok(match (op, args) {
            ("list", [ty, values @ ..]) if d == 0 => {
                let ty = core_type(ty, &env.ts)?;
                let values = self.exprs(values, env, d)?;
                format!("{{ let xs: Vec<{ty}> = vec![{values}]; xs }}")
            }
            ("map-empty", [ty]) if d == 0 => {
                format!(
                    "std::collections::BTreeMap::<String, {}>::new()",
                    core_type(ty, &env.ts)?
                )
            }
            ("for-each", [n, seq, body]) if d == 0 => {
                let seq = self.expr(seq, env, d)?;
                let mut scope = env.clone();
                let id = self.local(&mut scope, n)?;
                let body = self.expr(body, &scope, d)?;
                format!("for {id} in {{ let xs: Vec<_> = {seq}; xs }} {{ let _: () = {body}; }}")
            }
            (op, [path, cb]) if d == 0 && risp_kernel::RecordFormat::operation(op).is_some() => {
                let path = self.expr(path, env, d)?;
                let cb = self.expr(cb, env, d)?;
                let ty = match risp_kernel::RecordFormat::operation(op) {
                    Some(risp_kernel::RecordFormat::Csv) => "Vec<String>",
                    _ => "formats::Json",
                };
                let result = if op.starts_with("try-") {
                    "(true,((),String::new()))"
                } else {
                    "()"
                };
                format!("{{ let _: String = ({path}).clone(); let f = {cb}; meta_stream::<{ty}, _>(f); {result} }}")
            }
            (op, xs) if risp_kernel::is_script_primitive(op) && d == 0 => {
                let args = xs
                    .iter()
                    .enumerate()
                    .map(|(i, x)| {
                        let v = self.expr(x, env, d)?;
                        let place = x.atom().is_ok_and(|n| env.locals.contains_key(n))
                            || matches!(x.form(), Ok(("field", _)));
                        Ok(if place && risp_kernel::script_inspects(op, i) {
                            format!("({v}).clone()")
                        } else {
                            v
                        })
                    })
                    .collect::<Result<Vec<_>>>()?;
                if risp_kernel::is_numeric_op(op) {
                    return Ok(format!(
                        "numbers::{}({})",
                        op.replace('-', "_"),
                        args.join(", ")
                    ));
                }
                crate::format_ops::emit(op, &args).unwrap_or_else(|| {
                    format!("meta_{}({})", op.replace('-', "_"), args.join(", "))
                })
            }
            (op, xs) if host_method(op).is_some() && d == 0 => {
                self.host_io = true;
                let call = format!(
                    "meta_{}({})",
                    host_method(op).unwrap(),
                    self.exprs(xs, env, d)?
                );
                if op.starts_with("try-") {
                    format!("(true, ({call}, String::new()))")
                } else {
                    call
                }
            }
            ("unit", []) => "()".into(),
            ("symbol", [s]) if identifier(s.atom()?) => format!("Sym({:?})", s.atom()?),
            ("quote", [data]) => datum(data)?,
            ("field", [p, i]) if matches!(i.atom()?, "0" | "1") => {
                format!("({}).{}", self.expr(p, env, d)?, i.atom()?)
            }
            ("pair", xs) => format!("({})", self.exprs(xs, env, d)?),
            (
                "add" | "is-zero" | "symbol-equal" | "cons" | "u32->datum" | "bool->datum"
                | "symbol->datum",
                xs,
            ) => {
                let f = match op {
                    "add" => "add32",
                    "is-zero" => "is_zero",
                    "symbol-equal" => "sym_eq",
                    "cons" => "make_cons",
                    "u32->datum" => "Dat::Num",
                    "bool->datum" => "Dat::Bool",
                    _ => "Dat::Sym",
                };
                format!("{}({})", f, self.exprs(xs, env, d)?)
            }
            (op @ ("ok" | "result-ok"), [v])
                if d == 0 && (op == "result-ok" || !self.globals.contains_key("ok")) =>
            {
                format!("Ok::<_, String>({})", self.expr(v, env, d)?)
            }
            (op @ ("err" | "result-err"), [k, v])
                if d == 0 && (op == "result-err" || !self.globals.contains_key("err")) =>
            {
                format!(
                    "Err::<{}, String>({})",
                    core_type(k, &env.ts)?,
                    self.expr(v, env, d)?
                )
            }
            ("from-tagged", [v]) if d == 0 => {
                format!("meta_from_tagged({})", self.expr(v, env, d)?)
            }
            ("from-checked", [v, msg]) if d == 0 => format!(
                "meta_from_checked({}, {})",
                self.expr(v, env, d)?,
                self.expr(msg, env, d)?
            ),
            ("match-result", [v, ok, err]) if d == 0 => {
                let value = self.expr(v, env, d)?;
                let mut branches = Vec::new();
                for (tree, want, ctor) in [(ok, "ok", "Ok"), (err, "err", "Err")] {
                    let (tag, [n, body]) = tree.form()? else {
                        return Err(bad(tree, "malformed result arm"));
                    };
                    if tag != want {
                        return Err(bad(tree, "invalid result arm order"));
                    }
                    let mut local = env.clone();
                    let id = self.local(&mut local, n)?;
                    branches.push(format!(
                        "{ctor}({id}) => {{ {} }}",
                        self.expr(body, &local, d)?
                    ));
                }
                format!("match meta_outcome({value}) {{ {} }}", branches.join(", "))
            }
            ("if", [c, y, n]) => format!(
                "if ({}) {{ {} }} else {{ {} }}",
                self.expr(c, env, d)?,
                self.expr(y, env, d)?,
                self.expr(n, env, d)?
            ),
            ("load", [r]) => format!("(*{})", self.expr(r, env, d)?),
            ("share", [p]) => format!("&{}", self.expr(p, env, d)?),
            ("reborrow", [r]) => format!("&*{}", self.expr(r, env, d)?),
            ("begin", [stmts @ .., result]) => {
                let label = stmts
                    .iter()
                    .any(|s| matches!(s.form(), Ok(("let-ok", _))))
                    .then(|| self.fresh("block"));
                let mut block = label
                    .as_ref()
                    .map_or_else(|| "{ ".to_owned(), |l| format!("'{l}: {{ "));
                let mut local = env.clone();
                for s in stmts {
                    block.push_str(&self.stmt(s, &mut local, label.as_deref())?);
                }
                format!("{} {} }}", block, self.expr(result, &local, d)?)
            }
            ("invoke", [f, actuals @ ..]) => format!(
                "({})({})",
                self.expr(f, env, d)?,
                self.exprs(actuals, env, d)?
            ),
            ("fn-val", [n, ts @ ..]) => {
                let h = self.header(n)?.clone();
                let actual = types(ts, &env.ts)?;
                if h.generics.len() != ts.len() {
                    return Err(bad(n, "type argument count"));
                }
                let substitution = h
                    .generics
                    .into_iter()
                    .map(|(n, _)| n)
                    .zip(actual.iter().cloned())
                    .collect();
                let ptr = format!(
                    "fn({}) -> {}",
                    types(&h.args, &substitution)?.join(", "),
                    core_type(&h.result, &substitution)?
                );
                let inst = if actual.is_empty() {
                    String::new()
                } else {
                    format!("::<{}>", actual.join(", "))
                };
                let tmp = self.fresh("tmp");
                format!("{{ let {tmp}: {ptr} = {}{}; {tmp} }}", h.target, inst)
            }
            ("lambda", [ps, r, body]) => {
                let mut own = Scope {
                    locals: env.locals.clone(),
                    frame_only: env.frame_only.clone(),
                    ..Scope::default()
                };
                let parameters = self.parameters(ps, &mut own)?;
                let outer_uses = self.lambda_uses.replace(BTreeSet::new());
                let body = self.expr(body, &own, 0)?;
                let used = std::mem::replace(&mut self.lambda_uses, outer_uses).unwrap();
                let captures = env
                    .locals
                    .values()
                    .filter(|id| used.contains(*id))
                    .collect::<Vec<_>>();
                if captures.iter().any(|id| env.frame_only.contains(*id)) {
                    return Err(bad(
                        t,
                        "closures capture only immutable, owned bindings of ground type",
                    ));
                }
                if let Some(parent) = &mut self.lambda_uses {
                    parent.extend(captures.iter().map(|id| (*id).clone()));
                }
                let ret = core_type(r, &own.ts)?;
                let ts = params(ps)?
                    .into_iter()
                    .map(|(_, ty, _)| core_type(ty, &own.ts))
                    .collect::<Result<Vec<_>>>()?;
                let name = self.fresh("lam");
                let tmp = self.fresh("tmp");
                let ptr = format!("fn({}) -> {ret}", ts.join(", "));
                if captures.is_empty() {
                    writeln!(self.out, "fn {name}({parameters}) -> {ret} {{ {body} }}").unwrap();
                    format!("{{ let {tmp}: {ptr} = {name}; {tmp} }}")
                } else {
                    // The comparison image only type-checks the closure. Check each
                    // complete owner at creation (including a projected root),
                    // and the body under a fresh owned binding at invocation.
                    let cells = captures
                        .iter()
                        .map(|id| {
                            if self.scripts {
                                // Inferred loop element types can mention a type parameter.
                                // Their captures must be valid beyond this generic frame.
                                format!("meta_ground(&{id}); let {id} = {id}; ")
                            } else {
                                format!("let {id} = {id}; ")
                            }
                        })
                        .collect::<String>();
                    writeln!(self.out, "fn {name}({parameters}) -> {ret} {{ loop {{}} }}").unwrap();
                    format!("{{ let _ = move |{parameters}| -> {ret} {{ {cells}{body} }}; let {tmp}: {ptr} = {name}; {tmp} }}")
                }
            }
            ("match-datum" | "match-ref", [subject, arms @ ..]) => {
                self.match_datum(op == "match-ref", subject, arms, env)?
            }
            ("code", [ps, r, body]) if d > 0 => self.code(ps, r, body, env, d)?,
            ("lift", [ty, x]) if d > 0 => {
                let ty = core_type(ty, &env.ts)?;
                format!(
                    "{{ let _: {ty} = {}; marker::<(),{ty}>() }}",
                    self.expr(x, env, d)?
                )
            }
            ("glet", [n, ty, x, body]) if d > 0 => {
                let value = self.expr(x, env, d)?;
                let mut local = env.clone();
                let name = self.local(&mut local, n)?;
                format!(
                    "{{ let {name}: {} = {value}; {} }}",
                    core_type(ty, &env.ts)?,
                    self.expr(body, &local, d)?
                )
            }
            ("fold-u32", [count, acc, step]) if d > 0 => {
                let [n, ty, x] = acc.list()? else {
                    return Err(bad(acc, "invalid fold binder"));
                };
                let count_expr = self.expr(count, env, d)?;
                let init = self.expr(x, env, d)?;
                let mut local = env.clone();
                let letname = self.local(&mut local, n)?;
                let count = self.fresh("count");
                format!("{{ let {count}: u32 = {count_expr}; let mut {letname}: {} = {init}; for _ in 0u32..{count} {{ {letname} = {}; }} {letname} }}",core_type(ty,&env.ts)?,self.expr(step,&local,d)?)
            }
            _ => {
                let h = self.header(head)?.target.clone();
                format!("{}({})", h, self.exprs(args, env, d)?)
            }
        })
    }
    fn stmt(&mut self, t: &Tree, env: &mut Scope, block: Option<&str>) -> Result<String> {
        Ok(match t.form()? {
            (op @ ("let" | "let-mut" | "let-ok"), [n, x]) => {
                let value = self.expr(x, env, 0)?;
                let name = self.local(env, n)?;
                match op {
                    "let-mut" => {
                        env.frame_only.insert(name.clone());
                        format!("let mut {name} = {value}; ")
                    }
                    "let-ok" => {
                        let block = block.ok_or_else(|| bad(t, "let-ok needs a block"))?;
                        format!("let {name} = match meta_outcome({value}) {{ Ok(v) => v, Err(msg) => break '{block} Err(msg) }}; ")
                    }
                    _ => format!("let {name} = {value}; "),
                }
            }
            (op @ ("let" | "let-mut"), [n, ty, x]) => {
                let value = self.expr(x, env, 0)?;
                let name = self.local(env, n)?;
                if op == "let-mut" || mentions_parameter(ty, &env.ts) {
                    env.frame_only.insert(name.clone());
                }
                format!(
                    "let {}{name}: {} = {value}; ",
                    if op == "let-mut" { "mut " } else { "" },
                    core_type(ty, &env.ts)?
                )
            }
            ("borrow", [n, m, p]) => {
                let target = self.expr(p, env, 0)?;
                let value = if let Ok(op) = m.atom() {
                    match op {
                        "shared" => format!("&{target}"),
                        "unique" => format!("&mut {target}"),
                        _ => return Err(bad(m, "invalid mode")),
                    }
                } else {
                    let ("via", [v]) = m.form()? else {
                        return Err(bad(m, "invalid view application"));
                    };
                    let h = self.header(v)?;
                    format!(
                        "{}(&{}{})",
                        h.target,
                        if h.view == Some(true) { "mut " } else { "" },
                        target
                    )
                };
                let name = self.local(env, n)?;
                env.frame_only.insert(name.clone());
                format!("let {name} = {value}; ")
            }
            ("assign-root", [p, x]) => {
                format!("{} = {}; ", self.expr(p, env, 0)?, self.expr(x, env, 0)?)
            }
            (op @ ("write-ref" | "replace-place"), [p, x]) => {
                let tmp = self.fresh("tmp");
                format!(
                    "{{ let {tmp} = {}; put(&mut {}{}, {tmp}); }} ",
                    self.expr(x, env, 0)?,
                    if op == "write-ref" { "*" } else { "" },
                    self.expr(p, env, 0)?
                )
            }
            ("touch", [r]) => format!("seen(&*{}); ", self.expr(r, env, 0)?),
            ("drop", [x]) => format!("std::mem::drop({}); ", self.expr(x, env, 0)?),
            (op, _)
                if op == "for-each"
                    || host_method(op).is_some()
                    || risp_kernel::RecordFormat::operation(op).is_some() =>
            {
                format!("let _: () = {}; ", self.expr(t, env, 0)?)
            }
            _ => return Err(bad(t, "malformed statement")),
        })
    }
    fn match_datum(
        &mut self,
        shared: bool,
        subject: &Tree,
        arms: &[Tree],
        env: &Scope,
    ) -> Result<String> {
        let val = self.expr(subject, env, 0)?;
        let sub = self.fresh("tmp");
        let mut out = if shared {
            format!("{{ let {sub}: &Dat = &*{val}; match {sub} {{ ")
        } else {
            format!("{{ let {sub}: Dat = {val}; match {sub} {{ ")
        };
        if arms.len() != 5 {
            return Err(bad(subject, "datum arm count"));
        }
        for (i, arm) in arms.iter().enumerate() {
            let (tag, xs) = arm.form()?;
            let expected = ["nil", "bool", "num", "sym", "cons"][i];
            if tag != expected {
                return Err(bad(arm, "datum arm order"));
            }
            let mut local = env.clone();
            let mut bind = String::new();
            let (pat, body) = match xs {
                [e] if i == 0 => ("Dat::Nil".into(), e),
                [ps, e] => {
                    let ps = ps.list()?;
                    if ps.len() != if i == 4 { 2 } else { 1 } {
                        return Err(bad(arm, "datum arm binder count"));
                    }
                    let mut slots = vec![];
                    for n in ps {
                        let id = self.local(&mut local, n)?;
                        if shared && i == 4 {
                            local.frame_only.insert(id.clone());
                        }
                        let raw = self.fresh("p");
                        let rhs = match (shared, i == 4) {
                            (true, true) => format!("{raw}.as_ref()"),
                            (false, false) => raw.clone(),
                            _ => format!("*{raw}"),
                        };
                        write!(bind, "let {id} = {rhs}; ").unwrap();
                        slots.push(raw);
                    }
                    (
                        format!(
                            "Dat::{}({})",
                            ["", "Bool", "Num", "Sym", "Cons"][i],
                            slots.join(", ")
                        ),
                        e,
                    )
                }
                _ => return Err(bad(arm, "malformed match arm")),
            };
            write!(
                out,
                "{pat} => {{ {bind}{} }}, ",
                self.expr(body, &local, 0)?
            )
            .unwrap();
        }
        out.push_str("} }");
        Ok(out)
    }
    fn stub(&mut self, source_name: &str, ts: &[Tree], r: &Tree) -> Result<()> {
        let f = self.fresh("stub");
        let ty = core_type(r, &Names::new())?;
        let ts_repr = types(ts, &Names::new())?
            .iter()
            .map(|s| format!("_: {s}"))
            .collect::<Vec<_>>();
        writeln!(
            self.out,
            "fn {f}({}) -> {ty} {{ loop {{}} }}",
            ts_repr.join(", ")
        )
        .unwrap();
        self.globals.insert(
            source_name.into(),
            Header {
                target: f,
                generics: vec![],
                args: ts.to_vec(),
                result: r.clone(),
                view: None,
            },
        );
        Ok(())
    }
    fn walk(&mut self, t: &Tree, level: usize, slots: &mut Vec<(String, Tree)>) -> Result<Tree> {
        let Node::List(xs) = &t.node else {
            return Ok(t.clone());
        };
        let op = xs.first().and_then(|x| x.atom().ok());
        if matches!(op, Some("quote" | "symbol")) {
            return Ok(t.clone());
        }
        if let [_, ps, ty, body] = xs.as_slice() {
            if op == Some("code") {
                return Ok(list(vec![
                    atom("code"),
                    ps.clone(),
                    ty.clone(),
                    self.walk(body, level + 1, slots)?,
                ]));
            }
        }
        if let [_, ts, ty, producer, actual @ ..] = xs.as_slice() {
            if op == Some("splice") {
                let actual = actual
                    .iter()
                    .map(|x| self.walk(x, level, slots))
                    .collect::<Result<Vec<_>>>()?;
                let mut output = if level == 1 {
                    let k = self.fresh("@slot");
                    self.stub(&k, ts.list()?, ty)?;
                    let input = tuple(&types(ts.list()?, &Names::new())?);
                    let result = core_type(ty, &Names::new())?;
                    slots.push((format!("fn({input}) -> {result}"), producer.clone()));
                    vec![atom(k)]
                } else {
                    vec![
                        atom("splice"),
                        ts.clone(),
                        ty.clone(),
                        self.walk(producer, level - 1, slots)?,
                    ]
                };
                output.extend(actual);
                return Ok(list(output));
            }
        }
        Ok(list(
            xs.iter()
                .map(|x| self.walk(x, level, slots))
                .collect::<Result<_>>()?,
        ))
    }
    fn code(&mut self, ps: &Tree, r: &Tree, body: &Tree, env: &Scope, d: usize) -> Result<String> {
        let mut slots = vec![];
        let body = self.walk(body, 1, &mut slots)?;
        let name = self.fresh("template");
        let mut scope = Scope::default();
        let p = self.parameters(ps, &mut scope)?;
        let result = core_type(r, &env.ts)?;
        let body = self.expr(&body, &scope, d - 1)?;
        writeln!(self.out, "fn {name}({p}) -> {result} {{ {body} }}").unwrap();
        let mut site = "{ ".to_owned();
        for (ty, producer) in slots {
            write!(site, "let _: {ty} = {}; ", self.expr(&producer, env, d)?).unwrap();
        }
        let inputs = params(ps)?
            .into_iter()
            .map(|(_, t, _)| core_type(t, &env.ts))
            .collect::<Result<Vec<_>>>()?;
        write!(site, "marker::<{},{}>() }}", tuple(&inputs), result).unwrap();
        Ok(site)
    }
    fn staged(&mut self, t: &Tree) -> Result<()> {
        let ("staged", [n, base, exports @ ..]) = t.form()? else {
            return Err(bad(t, "invalid staged envelope"));
        };
        let ("base", items) = base.form()? else {
            return Err(bad(base, "expected base"));
        };
        if exports.is_empty() {
            return Err(bad(t, "staged module requires an export"));
        }
        let depth = risp_kernel::word_literal(n.atom()?)
            .ok_or_else(|| bad(n, "invalid phase depth"))? as usize;
        if depth == 0 {
            return Err(bad(n, "phase depth must be positive"));
        }
        if depth > 128 {
            return Err(Error {
                kind: Kind::Limit,
                offset: n.start,
                message: "Limit(build): phase depth exceeds comparison budget".into(),
            });
        }
        self.out.push_str("\nfn opaque<A,R>(_: A) -> R { loop {} }\nfn marker<A,R>() -> fn(A)->R { opaque::<A,R> }\n");
        for item in items.iter().chain(exports) {
            self.register(item)?
        }
        for ex in exports {
            let (_, [name, ps, r, _]) = ex.form()? else {
                return Err(bad(ex, "invalid export"));
            };
            self.stub(name.atom()?, ps.list()?, r)?;
        }
        for i in items {
            self.item(i)?
        }
        for ex in exports {
            let ("emit", [_, ps, r, gen]) = ex.form()? else {
                return Err(bad(ex, "invalid generator"));
            };
            let mut want = format!(
                "fn({}) -> {}",
                tuple(&types(ps.list()?, &Names::new())?),
                core_type(r, &Names::new())?
            );
            for _ in 1..depth {
                want = format!("fn(()) -> {want}")
            }
            let g = self.fresh("build");
            let value = self.expr(gen, &Scope::default(), depth)?;
            writeln!(self.out, "fn {g}() -> {want} {{ {value} }}").unwrap();
        }
        Ok(())
    }
}

fn has_inferred_local(tree: &Tree) -> bool {
    let Node::List(xs) = &tree.node else {
        return false;
    };
    match tree.form() {
        Ok(("let" | "let-mut" | "let-ok", [_, _])) => true,
        Ok(("quote" | "symbol", _)) => false,
        _ => xs.iter().any(has_inferred_local),
    }
}

// Select extension declarations using written syntax, independently of source typing.
fn mentions(t: &Tree, pred: impl Fn(&str) -> bool + Copy) -> bool {
    match &t.node {
        Node::Atom(n) => pred(n),
        Node::List(xs) => {
            !matches!(
                xs.first().and_then(|h| h.atom().ok()),
                Some("quote" | "symbol")
            ) && xs.iter().any(|x| mentions(x, pred))
        }
        Node::String(_) => false,
    }
}

/// Generate a compile-only Rust image directly from written source. This
/// comparison API takes structurally resolved core or staged programs and
/// deliberately does not run the Risp ownership/type checker or generators.
pub fn comparison_image(source: &str) -> Result<String> {
    let mut items = read(source)?;
    items.retain(|i| !matches!(i.form(), Ok(("lf", _))));
    let mut image = Image {
        globals: BTreeMap::new(),
        serial: 0,
        out: PRELUDE.into(),
        host_io: false,
        scripts: items.iter().any(has_inferred_local)
            || items.iter().any(|i| {
                mentions(i, |s| {
                    risp_kernel::is_script_primitive(s)
                        || matches!(s, "List" | "Map" | "Result" | "match-result")
                })
            }),
        lambda_uses: None,
    };
    if items.len() == 1 && matches!(items[0].form(), Ok(("staged", _))) {
        image.staged(&items[0])?
    } else {
        for i in &items {
            image.register(i)?
        }
        for i in &items {
            image.item(i)?
        }
    }
    if items.iter().any(|i| {
        mentions(i, |s| {
            matches!(
                s,
                "from-tagged" | "from-checked" | "let-ok" | "match-result"
            )
        })
    }) {
        image.out.push_str(include_str!("comparison-result.in"));
    }
    if image.scripts {
        image.out.push_str(include_str!("comparison-script.in"));
    }
    use risp_kernel::ScriptLibrary::{Binary, Regex, Services};
    let uses_library = |lib| {
        items
            .iter()
            .any(|i| mentions(i, |s| risp_kernel::script_library(s) == Some(lib)))
    };
    if uses_library(Services)
        || items.iter().any(|i| {
            mentions(i, |s| {
                s == "Json"
                    || risp_kernel::is_format_op(s)
                    || risp_kernel::RecordFormat::operation(s).is_some()
            })
        })
    {
        crate::append_formats(&mut image.out);
    }
    for lib in [Binary, Regex, Services] {
        if uses_library(lib) {
            crate::append_library(&mut image.out, lib);
        }
    }
    if items.iter().any(|i| {
        mentions(i, |s| {
            matches!(s, "I64" | "F64" | "Date") || risp_kernel::is_numeric_op(s)
        })
    }) {
        crate::append_numbers(&mut image.out);
        if image.scripts {
            image
                .out
                .push_str("\nimpl MetaSortKey for numbers::Date {}\n");
        }
    }
    if image.host_io {
        // These signatures suffice for the compile-only comparison; this image is never invoked.
        image.out.push_str(include_str!("comparison-host.in"));
    }
    Ok(image.out)
}
