use crate::flow::{Event, Flow, Loans};
use crate::*;
use std::collections::{BTreeMap, BTreeSet};

#[path = "control.rs"]
mod control;
#[path = "domain.rs"]
mod domain;
#[path = "handlers.rs"]
mod handlers;
#[path = "result_check.rs"]
mod result_check;
#[path = "resumption.rs"]
mod resumption;

type Bounds = Vec<(String, bool)>;
type Env = BTreeMap<String, Binding>;
#[derive(Clone)]
enum Binding {
    Owner(Id, Type, bool),
    Handle(Id, Id, Type, bool),
} // binder, guard, referent, exclusive
struct Signatures {
    operations: BTreeMap<String, (Vec<Type>, Type)>,
    functions: BTreeMap<String, Signature>,
    views: BTreeMap<String, View>,
}
fn reserved(s: &str) -> bool {
    is_host_primitive(s)
        || is_script_primitive(s)
        || matches!(
            s,
            "Unit"
                | "Bool"
                | "U32"
                | "I64"
                | "F64"
                | "Date"
                | "Symbol"
                | "Bytes"
                | "Json"
                | "String"
                | "Datum"
                | "List"
                | "Map"
                | "for-each"
                | "Result"
                | "result-ok"
                | "result-err"
                | "match-result"
                | "let-ok"
                | "from-checked"
                | "from-tagged"
                | "Pair"
                | "Fn"
                | "Cont"
                | "cont"
                | "resume"
                | "handle"
                | "perform"
                | "Copy"
                | "def"
                | "view"
                | "ref"
                | "ref-mut"
                | "mut"
                | "shared"
                | "unique"
                | "via"
                | "project"
                | "field"
                | "share"
                | "reborrow"
                | "unit"
                | "symbol"
                | "quote"
                | "pair"
                | "cons"
                | "bool->datum"
                | "symbol->datum"
                | "u32->datum"
                | "add"
                | "is-zero"
                | "symbol-equal"
                | "if"
                | "begin"
                | "inst"
                | "fn-val"
                | "invoke"
                | "lambda"
                | "load"
                | "match-datum"
                | "match-ref"
                | "nil"
                | "bool"
                | "num"
                | "sym"
                | "let"
                | "let-mut"
                | "borrow"
                | "assign-root"
                | "replace-place"
                | "write-ref"
                | "touch"
                | "drop"
        )
}
use binding_name as name;
pub fn binding_name(t: &Tree) -> Result<String> {
    let s = t.atom()?;
    if !identifier(s) || reserved(s) {
        return Err(t.front("expected nonreserved binding name"));
    }
    Ok(s.into())
}
fn literal_id(t: &Tree) -> Result<String> {
    let s = t.atom()?;
    if !identifier(s) {
        return Err(t.front("expected literal symbol"));
    }
    Ok(s.into())
}
fn idx(t: &Tree) -> Result<usize> {
    match t.atom()? {
        "0" => Ok(0),
        "1" => Ok(1),
        _ => Err(t.front("expected field index 0 or 1")),
    }
}
fn ty(t: &Tree, gs: &[(String, bool)]) -> Result<Type> {
    match &t.node {
        Node::Atom(n) => Ok(match n.as_str() {
            "Unit" => Type::Unit,
            "Bool" => Type::Bool,
            "U32" => Type::U32,
            "I64" => Type::I64,
            "F64" => Type::F64,
            "Date" => Type::Date,
            "Symbol" => Type::Symbol,
            "String" => Type::String,
            "Bytes" => Type::Bytes,
            "Json" => Type::Json,
            "Datum" => Type::Datum,
            _ if gs.iter().any(|(p, _)| n == p) => Type::Var(n.clone()),
            _ => return Err(t.front("unknown data type")),
        }),
        Node::String(_) => Err(t.front("expected a data type")),
        Node::List(_) => match t.form()? {
            ("Cont", [_, _]) => {
                Err(t.bad("Cont belongs only on the final immutable parameter of a CPS function"))
            }
            ("Result", [k]) => Ok(Type::Outcome(Box::new(ty(k, gs)?))),
            ("List", [k]) => Ok(Type::List(Box::new(ty(k, gs)?))),
            ("Map", [k]) => Ok(Type::Map(Box::new(ty(k, gs)?))),
            ("Pair", [a, b]) => Ok(Type::Pair(Box::new(ty(a, gs)?), Box::new(ty(b, gs)?))),
            ("Fn", [args, res]) => {
                let result = ty(res, gs)?;
                let args = args.list()?;
                let mut inputs = Vec::with_capacity(args.len());
                for (i, arg) in args.iter().enumerate() {
                    let input = if i + 1 == args.len() {
                        control::formal(arg, gs)?
                    } else {
                        ty(arg, gs)?
                    };
                    if let Type::Cont(_, answer) = &input {
                        same(arg, answer, &result)?;
                    }
                    inputs.push(input);
                }
                Ok(Type::Fn(inputs, Box::new(result)))
            }
            _ => Err(t.front("malformed data type")),
        },
    }
}
fn bounds(t: &Tree) -> Result<Bounds> {
    let mut gs = vec![];
    for g in t.list()? {
        let (n, b) = match g.list()? {
            [p] => (name(p)?, false),
            [p, c] if c.atom()? == "Copy" => (name(p)?, true),
            _ => return Err(g.front("malformed type parameter")),
        };
        if gs.iter().any(|(k, _)| k == &n) {
            return Err(g.front("duplicate type parameter"));
        }
        gs.push((n, b));
    }
    Ok(gs)
}
fn params(t: &Tree, gs: &[(String, bool)], shared: bool) -> Result<Vec<Param>> {
    let mut seen = BTreeSet::new();
    let mut ps = vec![];
    for p in t.list()? {
        let (m, n, k) = match p.list()? {
            [n, k] => (Mode::Owned, n, k),
            [m, n, k] => match m.atom()? {
                "mut" => (Mode::Mut, n, k),
                "shared" if shared => (Mode::Shared, n, k),
                _ => return Err(p.front("invalid parameter mode")),
            },
            _ => return Err(p.front("malformed formal")),
        };
        let n = name(n)?;
        if !seen.insert(n.clone()) {
            return Err(p.front("duplicate formal"));
        }
        ps.push(Param {
            id: ps.len(),
            name: n,
            ty: control::formal(k, gs)?,
            mode: m,
        })
    }
    Ok(ps)
}
fn same(t: &Tree, found: &Type, expected: &Type) -> Result<()> {
    if found == expected {
        Ok(())
    } else {
        Err(t.bad(format!("expected {expected:?}, got {found:?}")))
    }
}
fn project(t: &Tree, kind: Type, i: usize) -> Result<Type> {
    if let Type::Pair(a, b) = kind {
        Ok(if i == 0 { *a } else { *b })
    } else {
        Err(t.bad("field projects a non-pair type"))
    }
}
fn quote(t: &Tree) -> Result<Datum> {
    Ok(match &t.node {
        Node::String(_) => return Err(t.front("a string literal is a String, not a Datum")),
        Node::Atom(n) => match n.as_str() {
            "#t" => Datum::Bool(true),
            "#f" => Datum::Bool(false),
            _ if numeric_literal(n).is_some() => {
                return Err(t.front("numeric datum must be a U32 word"))
            }
            _ if n.contains('.') => {
                return Err(t.front("qualified operations are not datum symbols"))
            }
            _ => n
                .parse()
                .map(Datum::Num)
                .unwrap_or_else(|_| Datum::Sym(n.clone())),
        },
        Node::List(xs) => {
            let mut tail = Datum::Nil;
            for h in xs.iter().rev() {
                tail = Datum::Cons(Box::new(quote(h)?), Box::new(tail));
            }
            tail
        }
    })
}
fn scalar_number(s: &str) -> Option<(Type, Value)> {
    numeric_literal(s).or_else(|| word_literal(s).map(|n| (Type::U32, Value::U32(n))))
}
fn constant(t: &Tree) -> Result<Expr> {
    let (ty, node) = match &t.node {
        Node::String(s) => (Type::String, ExprNode::Literal(Value::String(s.clone()))),
        Node::Atom(s) => match s.as_str() {
            "#t" | "#f" => (Type::Bool, ExprNode::Literal(Value::Bool(s == "#t"))),
            _ => {
                let (ty, value) =
                    scalar_number(s).ok_or_else(|| t.front("expected view constant"))?;
                (ty, ExprNode::Literal(value))
            }
        },
        Node::List(_) => match t.form()? {
            ("unit", []) => (Type::Unit, ExprNode::Literal(Value::Unit)),
            ("symbol", [s]) => (
                Type::Symbol,
                ExprNode::Literal(Value::Symbol(literal_id(s)?)),
            ),
            ("quote", [d]) => (Type::Datum, ExprNode::Literal(Value::Datum(quote(d)?))),
            ("pair", [a, b]) => {
                let a = constant(a)?;
                let b = constant(b)?;
                (
                    Type::Pair(Box::new(a.ty.clone()), Box::new(b.ty.clone())),
                    ExprNode::Primitive("pair".into(), vec![a, b]),
                )
            }
            _ => return Err(t.front("expected view constant")),
        },
    };
    Ok(Expr {
        ty,
        node,
        offset: t.start,
        statement_offsets: vec![],
    })
}
fn parse_view(t: &Tree, life: &Tree, args: &Tree, ret: &Tree, body: &Tree) -> Result<View> {
    let l = match life.list()? {
        [l] => name(l)?,
        _ => return Err(life.front("view needs one lifetime")),
    };
    let arg = match args.list()? {
        [a] => a,
        _ => return Err(args.front("view needs one parameter")),
    };
    let (n, a) = match arg.list()? {
        [n, a] => (name(n)?, a),
        _ => return Err(arg.front("malformed view input")),
    };
    let reference = |a: &Tree| -> Result<(bool, Type)> {
        match a.form()? {
            (m, [v, k]) if matches!(m, "ref" | "ref-mut") && v.atom()? == l => {
                Ok((m == "ref-mut", ty(k, &[])?))
            }
            _ => Err(a.front("malformed view reference type")),
        }
    };
    let (unique, input) = reference(a)?;
    let (um, output) = reference(ret)?;
    if unique != um {
        return Err(t.front("view changes reference mode"));
    }
    let mut scope = BTreeMap::from([(n, (true, input.clone()))]);
    let mut b = body;
    let mut locals = vec![];
    let path = loop {
        match b.form()? {
            (op @ ("let" | "let-mut"), [n, k, val, tail]) => {
                let k = ty(k, &[])?;
                let e = constant(val)?;
                same(val, &e.ty, &k)?;
                locals.push((op == "let-mut", k.clone(), e));
                scope.insert(name(n)?, (false, k));
                b = tail
            }
            ("project", [n, fields @ ..]) => {
                let (input_origin, mut target) = scope
                    .get(n.atom()?)
                    .cloned()
                    .ok_or_else(|| n.front("unknown view root"))?;
                let mut path = vec![];
                for f in fields {
                    let i = idx(f)?;
                    target = project(f, target, i)?;
                    path.push(i)
                }
                same(b, &target, &output)?;
                if !input_origin {
                    return Err(b.bad("view returns an address into its own frame"));
                }
                break path;
            }
            _ => return Err(b.front("malformed view body")),
        }
    };
    Ok(View {
        unique,
        input,
        output,
        path,
        locals,
    })
}

pub fn prepare(source: &str) -> Result<Ready> {
    let trees = read(source)?;
    prepare_trees(&trees)
}

/// Check reader trees while preserving their source offsets.
pub fn prepare_trees(trees: &[Tree]) -> Result<Ready> {
    let mut pending: Vec<_> = trees.iter().map(|t| (t, 0)).collect();
    while let Some((t, depth)) = pending.pop() {
        if depth > 256 {
            return Err(err(
                Kind::Limit,
                t.start,
                "Limit(preparation): tree nesting",
            ));
        }
        match &t.node {
            Node::Atom(a) if !crate::read::valid_atom(a) => {
                return Err(t.front("invalid atom in tree"))
            }
            Node::List(xs) => pending.extend(xs.iter().map(|t| (t, depth + 1))),
            _ => {}
        }
    }
    match check_trees(trees) {
        Err(e) if e.kind == Kind::StaticError => {
            domain::check(trees)?;
            Err(e)
        }
        other => other,
    }
}
fn check_trees(trees: &[Tree]) -> Result<Ready> {
    let mut sigs = Signatures {
        operations: BTreeMap::new(),
        functions: BTreeMap::new(),
        views: BTreeMap::new(),
    };
    let mut bodies = vec![];
    let mut names = BTreeSet::new();
    for t in trees {
        let (op, args) = t.form()?;
        let (n, rest) = args
            .split_first()
            .ok_or_else(|| t.front("expected top-level item name"))?;
        let n = name(n)?;
        if !names.insert(n.clone()) {
            return Err(t.front("duplicate global"));
        }
        match (op, rest) {
            ("effect", ops) => handlers::declare(&mut sigs.operations, t, &n, ops)?,
            ("def", [gs, ps, r, b]) => {
                let gs = bounds(gs)?;
                let ps = params(ps, &gs, true)?;
                let result = ty(r, &gs)?;
                control::signature(t, &ps, &result)?;
                sigs.functions.insert(
                    n.clone(),
                    Signature {
                        generics: gs,
                        params: ps,
                        result,
                    },
                );
                bodies.push((n, b))
            }
            ("view", [l, p, r, b]) => {
                sigs.views.insert(n, parse_view(t, l, p, r, b)?);
            }
            _ => return Err(t.front("expected ordinary def, view or effect")),
        }
    }
    let public = bodies.iter().map(|(n, _)| n.clone()).collect();
    let mut functions = BTreeMap::new();
    for (n, b) in bodies {
        let sig = sigs.functions[&n].clone();
        let f = check_function(&sigs, &mut functions, sig, b)?;
        functions.insert(n, f);
    }
    let effects = effects::Effects::analyze(&functions, &sigs.views);
    Ok(Ready {
        operations: sigs.operations,
        effects,
        functions,
        public,
        views: sigs.views,
    })
}

struct Checker<'a> {
    sigs: &'a Signatures,
    functions: &'a mut BTreeMap<String, Function>,
    gs: Bounds,
    next: Id,
    control_uses: usize,
    flow: Vec<Flow>,
    loans: Loans,
}
fn root(id: Id) -> Place {
    Place {
        root: id,
        fields: vec![],
    }
}
fn check_function(
    sigs: &Signatures,
    functions: &mut BTreeMap<String, Function>,
    signature: Signature,
    b: &Tree,
) -> Result<Function> {
    let mut c = Checker {
        sigs,
        functions,
        gs: signature.generics.clone(),
        next: signature.params.len(),
        control_uses: 0,
        flow: vec![],
        loans: Loans::new(),
    };
    let mut env = Env::new();
    for p in &signature.params {
        let binder = if p.mode == Mode::Shared {
            c.loans.insert(p.id, (root(p.id), false));
            Binding::Handle(p.id, p.id, p.ty.clone(), false)
        } else {
            c.emit(b, Event::Bind(root(p.id), p.ty.clone()));
            Binding::Owner(p.id, p.ty.clone(), p.mode == Mode::Mut)
        };
        env.insert(p.name.clone(), binder);
    }
    let body = c.expr(b, &env)?;
    same(b, &body.ty, &signature.result)?;
    if let Some(k) = signature
        .params
        .last()
        .filter(|p| matches!(p.ty, Type::Cont(..)))
    {
        control::check_tail(&body, k.id, c.control_uses)?;
    }
    flow::check(&c.flow, &c.loans)?;
    Ok(Function {
        signature,
        body,
        flow: c.flow,
        loans: c.loans,
    })
}
impl Checker<'_> {
    fn fresh(&mut self) -> Id {
        let id = self.next;
        self.next += 1;
        id
    }
    fn emit(&mut self, t: &Tree, e: Event) {
        self.flow.push(Flow::At(t.start, e))
    }
    fn handle(&self, t: &Tree, env: &Env) -> Result<(Id, Id, Type, bool)> {
        if let Some(Binding::Handle(id, g, k, u)) = env.get(t.atom()?) {
            Ok((*id, *g, k.clone(), *u))
        } else {
            Err(t.front("expected a reference binder"))
        }
    }
    fn place(&self, t: &Tree, env: &Env) -> Result<(Place, Type, bool)> {
        match &t.node {
            Node::Atom(n) => {
                if let Some(Binding::Owner(id, k, m)) = env.get(n) {
                    if matches!(k, Type::Cont(..)) {
                        return Err(t.bad(
                            "a continuation may only be resumed or forwarded in tail position",
                        ));
                    }
                    Ok((root(*id), k.clone(), *m))
                } else {
                    Err(t.front(format!("unknown owner {n}")))
                }
            }
            Node::String(_) => Err(t.front("expected place")),
            Node::List(_) => match t.form()? {
                ("field", [base, f]) => {
                    let (mut p, k, m) = self.place(base, env)?;
                    let i = idx(f)?;
                    p.fields.push(i);
                    Ok((p, project(t, k, i)?, m))
                }
                _ => Err(t.front("expected place")),
            },
        }
    }
    fn signature(&self, n: &Tree, ts: &[Tree]) -> Result<(String, Signature, Vec<Type>)> {
        let label = n.atom()?;
        let sig = self
            .sigs
            .functions
            .get(label)
            .ok_or_else(|| n.front(format!("unknown function {label}")))?;
        if sig.generics.len() != ts.len() {
            return Err(n.front("wrong type argument arity"));
        }
        let types = ts
            .iter()
            .map(|t| ty(t, &self.gs))
            .collect::<Result<Vec<_>>>()?;
        for ((_, bounded), k) in sig.generics.iter().zip(&types) {
            if *bounded && !k.copyable(&self.gs) {
                return Err(n.bad("type argument fails Copy bound"));
            }
        }
        Ok((label.into(), sig.clone(), types))
    }
    fn expected(&mut self, t: &Tree, e: &Env, k: &Type) -> Result<Expr> {
        let v = self.expr(t, e)?;
        same(t, &v.ty, k)?;
        Ok(v)
    }
    fn owned_actual(&mut self, t: &Tree, env: &Env, ty: &Type) -> Result<Expr> {
        if matches!(ty, Type::Cont(..)) {
            let operand = self.control_actual(t, env)?;
            same(t, &operand.ty, ty)?;
            Ok(operand)
        } else {
            self.expected(t, env, ty)
        }
    }
    fn branch(&mut self, t: &Tree, env: &Env) -> Result<(Expr, Vec<Flow>)> {
        let pos = self.flow.len();
        let value = self.expr(t, env)?;
        Ok((value, self.flow.split_off(pos)))
    }
    // Script primitives inspect certain operands without moving their
    // places. Preserve this rule when a handler splits their evaluation.
    fn inspected(&mut self, t: &Tree, env: &Env) -> Result<Expr> {
        let Ok((place, ty, _)) = self.place(t, env) else {
            return self.expr(t, env);
        };
        self.emit(t, Event::Value(place.clone(), ty.clone(), true));
        Ok(Expr {
            node: ExprNode::Place(place, true),
            ty,
            offset: t.start,
            statement_offsets: vec![],
        })
    }

    fn expr(&mut self, t: &Tree, env: &Env) -> Result<Expr> {
        let mut statement_offsets = vec![];
        let (k, node) = match &t.node {
            Node::String(s) => (Type::String, ExprNode::Literal(Value::String(s.clone()))),
            Node::Atom(n) if n == "#t" || n == "#f" => {
                (Type::Bool, ExprNode::Literal(Value::Bool(n == "#t")))
            }
            Node::Atom(n) => match scalar_number(n) {
                Some((ty, value)) => (ty, ExprNode::Literal(value)),
                None => self.value_place(t, env)?,
            },
            Node::List(xs) => {
                let (hd, ps) = xs
                    .split_first()
                    .ok_or_else(|| t.front("empty expression"))?;
                if let Node::List(_) = hd.node {
                    match hd.form()? {
                        ("inst", [n, ts @ ..]) if !ts.is_empty() => self.call(n, ts, ps, env)?,
                        _ => return Err(hd.front("malformed instantiated call")),
                    }
                } else {
                    match (hd.atom()?, ps) {
                        // The reader rejects '@'. Only checked handler lowering
                        // can create this pair of a transfer and an answer map.
                        ("@inspect", [value]) => return self.inspected(value, env),
                        ("@after", [transfer, action]) => {
                            let transfer = self.expr(transfer, env)?;
                            let action = self.expr(action, env)?;
                            (
                                transfer.ty.clone(),
                                ExprNode::Primitive("@after".into(), vec![transfer, action]),
                            )
                        }
                        ("perform", [op, args @ ..]) => self.perform(op, args, env)?,
                        ("handle", [body, clauses @ ..]) if !clauses.is_empty() => {
                            self.handled(body, clauses, env)?
                        }
                        ("handle" | "perform", _) => {
                            return Err(
                                t.front("expected an operation or a handled body and clauses")
                            )
                        }
                        (op @ ("ok" | "result-ok"), [v])
                            if op == "result-ok" || !self.sigs.functions.contains_key("ok") =>
                        {
                            let v = self.expr(v, env)?;
                            (
                                Type::Outcome(Box::new(v.ty.clone())),
                                ExprNode::Primitive("#success".into(), vec![v]),
                            )
                        }
                        (op @ ("err" | "result-err"), [k, msg])
                            if op == "result-err" || !self.sigs.functions.contains_key("err") =>
                        {
                            let k = ty(k, &self.gs)?;
                            let msg = self.expected(msg, env, &Type::String)?;
                            (
                                Type::Outcome(Box::new(k)),
                                ExprNode::Primitive("#failure".into(), vec![msg]),
                            )
                        }
                        ("from-tagged", [src]) => {
                            let v = self.expr(src, env)?;
                            let result = result_check::tagged(src, v)?;
                            (result.ty, result.node)
                        }
                        ("from-checked", [src, msg]) => {
                            let v = self.expr(src, env)?;
                            let k = result_check::checked_type(src, &v.ty)?.clone();
                            let msg = self.expected(msg, env, &Type::String)?;
                            (
                                Type::Outcome(Box::new(k)),
                                ExprNode::Primitive("#checked".into(), vec![v, msg]),
                            )
                        }
                        ("match-result", [src, ok, err]) => self.result_match(src, ok, err, env)?,
                        ("list", [k, items @ ..]) => {
                            let item = ty(k, &self.gs)?;
                            let values = items
                                .iter()
                                .map(|v| self.expected(v, env, &item))
                                .collect::<Result<_>>()?;
                            (
                                Type::List(Box::new(item)),
                                ExprNode::Primitive("list".into(), values),
                            )
                        }
                        ("map-empty", [k]) => (
                            Type::Map(Box::new(ty(k, &self.gs)?)),
                            ExprNode::Primitive("map-empty".into(), vec![]),
                        ),
                        ("for-each", [binder, items, body]) => {
                            let key = name(binder)?;
                            let seq = self.expr(items, env)?;
                            let Type::List(element) = &seq.ty else {
                                return Err(items.bad("for-each needs a List"));
                            };
                            let id = self.fresh();
                            let mut nested = env.clone();
                            nested.insert(key, Binding::Owner(id, (**element).clone(), false));
                            let start = self.flow.len();
                            self.emit(binder, Event::Bind(root(id), (**element).clone()));
                            let body = self.expected(body, &nested, &Type::Unit)?;
                            let loop_body = self.flow.split_off(start);
                            self.flow.push(Flow::Loop(loop_body));
                            (
                                Type::Unit,
                                ExprNode::ForEach(id, Box::new(seq), Box::new(body)),
                            )
                        }
                        (op, operands) if script::arity(op) == Some(operands.len()) => {
                            let values = operands
                                .iter()
                                .enumerate()
                                .map(|(i, v)| {
                                    if script::inspects(op, i) {
                                        return self.inspected(v, env);
                                    }
                                    self.expr(v, env)
                                })
                                .collect::<Result<Vec<_>>>()?;
                            let types = values.iter().map(|x| x.ty.clone()).collect::<Vec<_>>();
                            let result = script::result_type(op, &types).ok_or_else(|| {
                                t.bad(format!("invalid operand types for {op}: {types:?}"))
                            })?;
                            (result, ExprNode::Primitive(op.to_owned(), values))
                        }
                        ("unit", []) => (Type::Unit, ExprNode::Literal(Value::Unit)),
                        ("symbol", [s]) => (
                            Type::Symbol,
                            ExprNode::Literal(Value::Symbol(literal_id(s)?)),
                        ),
                        ("quote", [s]) => (Type::Datum, ExprNode::Literal(Value::Datum(quote(s)?))),
                        ("field", _) => self.value_place(t, env)?,
                        ("pair", [a, b]) => {
                            let a = self.expr(a, env)?;
                            let b = self.expr(b, env)?;
                            (
                                Type::Pair(Box::new(a.ty.clone()), Box::new(b.ty.clone())),
                                ExprNode::Primitive("pair".into(), vec![a, b]),
                            )
                        }
                        (
                            op @ ("cons" | "bool->datum" | "u32->datum" | "symbol->datum" | "add"
                            | "is-zero" | "symbol-equal"),
                            args,
                        ) => {
                            let (ins, res) = match op {
                                "cons" => (vec![Type::Datum, Type::Datum], Type::Datum),
                                "bool->datum" => (vec![Type::Bool], Type::Datum),
                                "u32->datum" => (vec![Type::U32], Type::Datum),
                                "symbol->datum" => (vec![Type::Symbol], Type::Datum),
                                "add" => (vec![Type::U32, Type::U32], Type::U32),
                                "is-zero" => (vec![Type::U32], Type::Bool),
                                _ => (vec![Type::Symbol, Type::Symbol], Type::Bool),
                            };
                            if args.len() != ins.len() {
                                return Err(t.front("malformed primitive"));
                            }
                            let vs = args
                                .iter()
                                .zip(ins)
                                .map(|(a, i)| self.expected(a, env, &i))
                                .collect::<Result<_>>()?;
                            (res, ExprNode::Primitive(op.into(), vs))
                        }
                        (op, args) if is_host_primitive(op) => {
                            let (inputs, result) = host_signature(op).unwrap();
                            if args.len() != inputs.len() {
                                return Err(t.front("wrong host primitive arity"));
                            }
                            let operands = args
                                .iter()
                                .zip(&inputs)
                                .map(|(x, ty)| self.expected(x, env, ty))
                                .collect::<Result<_>>()?;
                            (result, ExprNode::Primitive(op.into(), operands))
                        }
                        ("if", [c, a, b]) => {
                            let c = self.expected(c, env, &Type::Bool)?;
                            let (a, fa) = self.branch(a, env)?;
                            let (b, fb) = self.branch(b, env)?;
                            same(t, &b.ty, &a.ty)?;
                            self.flow.push(Flow::Fork(vec![fa, fb]));
                            (
                                a.ty.clone(),
                                ExprNode::If(Box::new(c), Box::new(a), Box::new(b)),
                            )
                        }
                        ("begin", [ss @ .., last]) => {
                            statement_offsets = ss.iter().map(|s| s.start).collect();
                            let mut scope = env.clone();
                            let (statements, result) = self.block_contents(ss, last, &mut scope)?;
                            (
                                result.ty.clone(),
                                ExprNode::Block(statements, Box::new(result)),
                            )
                        }
                        ("load", [r]) => {
                            let (id, g, k, _) = self.handle(r, env)?;
                            if !k.copyable(&self.gs) {
                                return Err(t.bad("load requires Copy"));
                            }
                            self.emit(r, Event::Use(g, false));
                            (k, ExprNode::Load(id))
                        }
                        ("fn-val", [n, ts @ ..]) => {
                            let (l, s, ts) = self.signature(n, ts)?;
                            if s.params.iter().any(|p| p.mode == Mode::Shared) {
                                return Err(t.bad("function value needs owned parameters"));
                            }
                            (
                                Type::Fn(
                                    s.params
                                        .iter()
                                        .map(|p| p.ty.substitute(&s.generics, &ts))
                                        .collect(),
                                    Box::new(s.result.substitute(&s.generics, &ts)),
                                ),
                                ExprNode::Function(l, ts),
                            )
                        }
                        ("invoke", [fun, args @ ..]) => {
                            let f = self.expr(fun, env)?;
                            if let Type::Fn(ps, r) = &f.ty {
                                if ps.len() != args.len() {
                                    return Err(t.bad("wrong invoke arity"));
                                }
                                let vs = args
                                    .iter()
                                    .zip(ps)
                                    .map(|(a, k)| self.owned_actual(a, env, k))
                                    .collect::<Result<_>>()?;
                                (*r.clone(), ExprNode::Invoke(Box::new(f), vs))
                            } else {
                                return Err(t.bad("expected function value"));
                            }
                        }
                        ("lambda", [ps, r, b]) => self.literal_function(t, ps, r, b, env, false)?,
                        ("resume", [k, arg]) => {
                            let key = self.take_continuation(k, env)?;
                            let Type::Cont(input, result) = &key.ty else {
                                unreachable!()
                            };
                            let value = self.expected(arg, env, input)?;
                            (
                                *result.clone(),
                                ExprNode::Invoke(Box::new(key), vec![value]),
                            )
                        }
                        ("cont", _) => return Err(t.bad(
                            "construct a continuation directly as the final argument of a CPS call",
                        )),
                        (op @ ("match-ref" | "match-datum"), [scrut, arms @ ..]) => {
                            self.match_expr(t, env, op == "match-ref", scrut, arms)?
                        }
                        (op, _) if reserved(op) => return Err(t.front("malformed core expression")),
                        _ => self.call(hd, &[], ps, env)?,
                    }
                }
            }
        };
        Ok(Expr {
            offset: t.start,
            ty: k,
            statement_offsets,
            node,
        })
    }
    fn literal_function(
        &mut self,
        t: &Tree,
        ps: &Tree,
        r: &Tree,
        b: &Tree,
        env: &Env,
        control: bool,
    ) -> Result<(Type, ExprNode)> {
        let ps = params(ps, &[], false)?;
        let r = ty(r, &[])?;
        self.lift_function(t, ps, r, b, env, control)
    }
    fn lift_function(
        &mut self,
        t: &Tree,
        ps: Vec<Param>,
        r: Type,
        b: &Tree,
        env: &Env,
        control: bool,
    ) -> Result<(Type, ExprNode)> {
        let k = if control {
            let [p] = ps.as_slice() else {
                return Err(t.bad("a continuation takes one immutable owned argument"));
            };
            if p.mode != Mode::Owned || matches!(p.ty, Type::Cont(..)) {
                return Err(t.bad("a continuation takes one immutable owned argument"));
            }
            Type::Cont(Box::new(p.ty.clone()), Box::new(r.clone()))
        } else {
            control::signature(t, &ps, &r)?;
            Type::Fn(
                ps.iter().map(|p| p.ty.clone()).collect(),
                Box::new(r.clone()),
            )
        };
        let free = domain::captures(self.sigs, &ps, b, env)?;
        let mut captures = Vec::with_capacity(free.len());
        for n in free {
            match &env[&n] {
                Binding::Owner(_, Type::Cont(..), _) => {
                    return Err(t.bad(
                        "a closure cannot capture a continuation; tail-forward its owner instead",
                    ));
                }
                Binding::Owner(id, ty, false) if ty.ground() => {
                    captures.push((*id, n, ty.clone()));
                }
                _ => {
                    return Err(
                        t.front("closures capture only immutable, owned bindings of ground type")
                    )
                }
            }
        }
        captures.sort_by_key(|(id, _, _)| *id);
        let mut saved = Vec::with_capacity(captures.len());
        let mut lifted = Vec::with_capacity(captures.len() + ps.len());
        for (outer, name, ty) in captures {
            let place = root(outer);
            let copy = ty.copyable(&self.gs);
            self.emit(t, Event::Value(place.clone(), ty.clone(), copy));
            saved.push(Expr {
                statement_offsets: vec![],
                offset: t.start,
                ty: ty.clone(),
                node: ExprNode::Place(place, copy),
            });
            lifted.push(Param {
                id: lifted.len(),
                name,
                ty,
                mode: Mode::Owned,
            });
        }
        for mut p in ps {
            p.id = lifted.len();
            lifted.push(p);
        }
        let f = check_function(
            self.sigs,
            self.functions,
            Signature {
                generics: vec![],
                params: lifted,
                result: r,
            },
            b,
        )?;
        let label = format!("#lambda{}", self.functions.len());
        self.functions.insert(label.clone(), f);
        let node = if saved.is_empty() && !control {
            ExprNode::Function(label, vec![])
        } else {
            ExprNode::Closure(label, saved)
        };
        Ok((k, node))
    }
    fn value_place(&mut self, t: &Tree, env: &Env) -> Result<(Type, ExprNode)> {
        let (p, k, _) = self.place(t, env)?;
        let cp = k.copyable(&self.gs);
        self.emit(t, Event::Value(p.clone(), k.clone(), cp));
        Ok((k, ExprNode::Place(p, cp)))
    }
    fn call(
        &mut self,
        n: &Tree,
        ts: &[Tree],
        args: &[Tree],
        env: &Env,
    ) -> Result<(Type, ExprNode)> {
        let (label, s, ts) = self.signature(n, ts)?;
        if args.len() != s.params.len() {
            return Err(n.bad("wrong call arity"));
        }
        let mut actuals = vec![];
        let mut pins = vec![];
        for (a, p) in args.iter().zip(&s.params) {
            let k = p.ty.substitute(&s.generics, &ts);
            let marker = a
                .form()
                .ok()
                .filter(|(op, _)| matches!(*op, "share" | "reborrow"));
            actuals.push(match (marker, p.mode) {
                (Some(("share", [q])), Mode::Shared) => {
                    let (path, v, _) = self.place(q, env)?;
                    same(a, &v, &k)?;
                    let g = self.fresh();
                    self.loans.insert(g, (path.clone(), false));
                    self.emit(a, Event::Issue(g, path.clone(), k, false));
                    pins.push(g);
                    Actual::Share(path)
                }
                (Some(("reborrow", [r])), Mode::Shared) => {
                    let (id, g, v, exclusive) = self.handle(r, env)?;
                    if exclusive {
                        return Err(a.bad("reborrow requires shared handle"));
                    }
                    same(a, &v, &k)?;
                    self.emit(a, Event::Use(g, false));
                    pins.push(g);
                    Actual::Reborrow(id)
                }
                (None, Mode::Owned | Mode::Mut) => Actual::Owned(self.owned_actual(a, env, &k)?),
                (Some((_, xs)), _) if xs.len() != 1 => {
                    return Err(a.front("malformed argument marker"))
                }
                _ => return Err(a.bad("argument passing mode mismatch")),
            });
        }
        self.emit(n, Event::Dispatch(pins));
        Ok((
            s.result.substitute(&s.generics, &ts),
            ExprNode::Call(label, ts, actuals),
        ))
    }
    fn match_expr(
        &mut self,
        t: &Tree,
        env: &Env,
        borrowed: bool,
        s: &Tree,
        arms: &[Tree],
    ) -> Result<(Type, ExprNode)> {
        if arms.len() != 5 {
            return Err(t.front("expected five ordered match arms"));
        }
        let (scrut, guard) = if borrowed {
            let (id, g, k, u) = self.handle(s, env)?;
            same(s, &k, &Type::Datum)?;
            if u {
                return Err(s.bad("match-ref requires shared handle"));
            }
            self.emit(s, Event::Use(g, false));
            (Scrutinee::Shared(id), Some(g))
        } else {
            (
                Scrutinee::Owned(Box::new(self.expected(s, env, &Type::Datum)?)),
                None,
            )
        };
        let mut typed = vec![];
        let mut forks = vec![];
        let mut result = None;
        for (arm, tag) in arms.iter().zip(["nil", "bool", "num", "sym", "cons"]) {
            let (op, xs) = arm.form()?;
            if op != tag {
                return Err(arm.front("incorrect match arm order"));
            }
            let (names, body) = match (tag, xs) {
                ("nil", [e]) => (&[][..], e),
                ("bool" | "num" | "sym" | "cons", [ns, e]) => (ns.list()?, e),
                _ => return Err(arm.front("malformed match arm")),
            };
            let ks = match tag {
                "nil" => vec![],
                "bool" => vec![Type::Bool],
                "num" => vec![Type::U32],
                "sym" => vec![Type::Symbol],
                _ => vec![Type::Datum, Type::Datum],
            };
            if names.len() != ks.len() {
                return Err(arm.front("wrong number of pattern binders"));
            }
            let mut seen = BTreeSet::new();
            let mut ids = vec![];
            let mut scope = env.clone();
            let at = self.flow.len();
            for (n, k) in names.iter().zip(ks) {
                let n = name(n)?;
                if !seen.insert(n.clone()) {
                    return Err(arm.front("duplicate pattern binder"));
                }
                let id = self.fresh();
                ids.push(id);
                if let Some(g) = guard.filter(|_| tag == "cons") {
                    scope.insert(n, Binding::Handle(id, g, k, false));
                } else {
                    self.emit(arm, Event::Bind(root(id), k.clone()));
                    scope.insert(n, Binding::Owner(id, k, false));
                }
            }
            let e = self.expr(body, &scope)?;
            if let Some(k) = &result {
                same(body, &e.ty, k)?
            } else {
                result = Some(e.ty.clone())
            }
            forks.push(self.flow.split_off(at));
            typed.push(Arm {
                binders: ids,
                expr: e,
            });
        }
        self.flow.push(Flow::Fork(forks));
        Ok((result.unwrap(), ExprNode::Match(scrut, typed)))
    }
    fn stmt(&mut self, t: &Tree, env: &mut Env) -> Result<Stmt> {
        match t.form()? {
            (op @ ("let" | "let-mut"), [n, annotation @ .., e]) if annotation.len() <= 1 => {
                let n = name(n)?;
                let e = match annotation {
                    [k] => self.expected(e, env, &ty(k, &self.gs)?)?,
                    _ => self.expr(e, env)?,
                };
                let k = e.ty.clone();
                let m = op == "let-mut";
                let id = self.fresh();
                self.emit(t, Event::Bind(root(id), k.clone()));
                env.insert(n, Binding::Owner(id, k.clone(), m));
                Ok(Stmt::Bind(id, m, k, e))
            }
            (op, _) if RecordFormat::operation(op).is_some() && !op.starts_with("try-") => {
                Ok(Stmt::Drop(self.expr(t, env)?))
            }
            ("perform" | "handle", _) => Ok(Stmt::Drop(self.expected(t, env, &Type::Unit)?)),
            ("for-each", _) => Ok(Stmt::Drop(self.expr(t, env)?)),
            ("drop", [e]) => Ok(Stmt::Drop(self.expr(e, env)?)),
            (op, _) if matches!(host_signature(op), Some((_, Type::Unit))) => {
                Ok(Stmt::Drop(self.expr(t, env)?))
            }
            ("borrow", [n, m, q]) => {
                let n = name(n)?;
                let (p, k, muta) = self.place(q, env)?;
                let (u, out, path) = match &m.node {
                    Node::Atom(a) if a == "shared" || a == "unique" => {
                        (a == "unique", k.clone(), vec![])
                    }
                    Node::List(_) => match m.form()? {
                        ("via", [label]) => {
                            let v = self
                                .sigs
                                .views
                                .get(label.atom()?)
                                .ok_or_else(|| label.front("unknown view"))?;
                            same(t, &k, &v.input)?;
                            (v.unique, v.output.clone(), v.path.clone())
                        }
                        _ => return Err(m.front("malformed via borrow")),
                    },
                    _ => return Err(m.front("unknown borrow mode")),
                };
                if u && !muta {
                    return Err(t.bad("exclusive borrow requires mutable root"));
                }
                let id = self.fresh();
                self.loans.insert(id, (p.clone(), u));
                self.emit(t, Event::Issue(id, p.clone(), k, u));
                env.insert(n, Binding::Handle(id, id, out, u));
                Ok(Stmt::Borrow {
                    id,
                    unique: u,
                    input: p,
                    projection: path,
                    via: m
                        .form()
                        .ok()
                        .map(|(_, xs)| xs[0].atom().unwrap().to_owned()),
                })
            }
            (op @ ("assign-root" | "replace-place"), [q, e]) => {
                let replace = op == "replace-place";
                if !replace {
                    q.atom()?;
                }
                let (p, k, m) = self.place(q, env)?;
                let e = self.expected(e, env, &k)?;
                if !m {
                    return Err(q.bad("write requires mutable owner"));
                }
                self.emit(t, Event::Assign(p.clone(), k, replace));
                Ok(if replace {
                    Stmt::Replace(p, e)
                } else {
                    Stmt::Assign(p, e)
                })
            }
            ("write-ref", [r, e]) => {
                let (id, g, k, u) = self.handle(r, env)?;
                let e = self.expected(e, env, &k)?;
                if !u {
                    return Err(r.bad("write-ref requires unique handle"));
                }
                self.emit(t, Event::Use(g, true));
                Ok(Stmt::Write(id, e))
            }
            ("touch", [r]) => {
                let (id, g, _, _) = self.handle(r, env)?;
                self.emit(t, Event::Use(g, false));
                Ok(Stmt::Touch(id))
            }
            _ => Err(t.front("malformed block statement")),
        }
    }
}
