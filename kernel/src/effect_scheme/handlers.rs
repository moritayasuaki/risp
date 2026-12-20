//! Stage rows alone lose the argument to a request and the callback supplied
//! by its resumption. Follow callback origins through the checked program in
//! that case. Each entry and latent stage has its own reachable call graph.
use super::*;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Target {
    name: String,
    environment: usize,
}

impl Target {
    fn named(name: &str) -> Self {
        Self {
            name: name.into(),
            environment: 0,
        }
    }
}

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
enum Origin {
    Function(Target),
    Argument(usize, usize),
    Resume(Target),
    Unknown,
}
type Values = BTreeSet<Origin>;
type Locals = BTreeMap<Id, Values>;
// Nearest clause per operation. Lifted clause names identify lexical sites.
type Scope = BTreeMap<String, Target>;

#[derive(Clone, PartialEq, Eq, PartialOrd, Ord)]
struct Call {
    name: String,
    args: Vec<Values>,
    scope: Scope,
}

#[derive(Default)]
struct CallState {
    returned: Values,
    writes: Locals,
}

#[derive(Default)]
struct Graph {
    calls: BTreeMap<Call, CallState>,
    // A handler can be installed recursively. Save *all* enclosing scopes
    // at its site rather than truncating the dynamic handler stack.
    outer: BTreeMap<Target, BTreeSet<Scope>>,
    after: BTreeMap<Target, Values>,
    current: Option<Call>,
    row: EffectScheme,
    changed: bool,
}

struct Solver<'a> {
    ready: &'a Ready,
    cap: usize,
    // Stored cells follow escaped closures across stages. Handlers do not.
    captures: BTreeMap<String, Vec<Vec<Values>>>,
    graph: Graph,
}

fn callable(ty: &Type) -> bool {
    !ty.ground() || ty.callback_depth() > 0
}

fn unknown(ty: &Type) -> Values {
    if callable(ty) {
        Values::from([Origin::Unknown])
    } else {
        Values::new()
    }
}

fn literal(value: &Value, out: &mut Values) {
    match value {
        Value::Function(name) => {
            out.insert(Origin::Function(Target::named(name)));
        }
        Value::Pair(a, b) => {
            literal(a, out);
            literal(b, out);
        }
        Value::List(vs) => vs.iter().for_each(|v| literal(v, out)),
        Value::Map(vs) => vs.values().for_each(|v| literal(v, out)),
        Value::Success(v) => literal(v, out),
        Value::Closure(..) | Value::Continuation(..) => {
            out.insert(Origin::Unknown);
        }
        _ => {}
    }
}

// In a straight-line body with one request, a deferred action runs at most
// once. Feeding its returned callback back into the same action would report
// the new callback's effects during creation, before anyone has invoked it.
// Ambiguous control flow and indirect calls use the general closure below.
fn single_request(body: &Expr) -> Option<&str> {
    let mut pending = vec![body];
    let mut request = None;
    while let Some(expr) = pending.pop() {
        match &expr.node {
            ExprNode::Literal(_)
            | ExprNode::Place(..)
            | ExprNode::Load(_)
            | ExprNode::Function(..) => {}
            ExprNode::Closure(_, cells) => pending.extend(cells),
            ExprNode::Primitive(op, args) => {
                if let Some(key) = op.strip_prefix("@perform:") {
                    if request.replace(key).is_some() {
                        return None;
                    }
                } else if op.starts_with('@')
                    || ListOp::from_name(op).is_some_and(ListOp::has_callback)
                    || crate::RecordFormat::operation(op).is_some()
                {
                    return None;
                }
                pending.extend(args);
            }
            ExprNode::Block(stmts, last) => {
                pending.push(last);
                for stmt in stmts {
                    match stmt {
                        Stmt::Bind(_, _, _, value)
                        | Stmt::Drop(value)
                        | Stmt::Assign(_, value)
                        | Stmt::Replace(_, value)
                        | Stmt::Write(_, value) => pending.push(value),
                        Stmt::Borrow { .. } | Stmt::Touch(_) => {}
                        Stmt::BindOk(..) => return None,
                    }
                }
            }
            _ => return None,
        }
    }
    request
}

fn always_maps_answer(body: &Expr) -> bool {
    match &body.node {
        ExprNode::Primitive(op, _) => op == "@after",
        ExprNode::Block(stmts, tail) => {
            !stmts.iter().any(|s| matches!(s, Stmt::BindOk(..))) && always_maps_answer(tail)
        }
        ExprNode::If(_, yes, no) => always_maps_answer(yes) && always_maps_answer(no),
        ExprNode::Match(_, arms) => arms.iter().all(|arm| always_maps_answer(&arm.expr)),
        _ => false,
    }
}

impl Solver<'_> {
    fn closure(&mut self, name: &str, cells: Vec<Values>) -> Target {
        // Keep independent factory invocations separate. Recursive factories
        // can capture previous instances, so join further environments at a
        // bounded allocation site instead of building unbounded value trees.
        const LIMIT: usize = 32;
        let saved = self
            .captures
            .entry(name.into())
            .or_insert_with(|| vec![vec![]]);
        let environment = if let Some(i) = saved.iter().position(|profile| *profile == cells) {
            i
        } else if saved.len() <= LIMIT {
            saved.push(cells);
            saved.len() - 1
        } else {
            for (cell, inputs) in saved[LIMIT].iter_mut().zip(cells) {
                let n = cell.len();
                cell.extend(inputs);
                self.graph.changed |= n != cell.len();
            }
            LIMIT
        };
        Target {
            name: name.into(),
            environment,
        }
    }

    fn call(&mut self, name: &str, args: Vec<Values>, scope: &Scope) -> Values {
        let key = Call {
            name: name.into(),
            args,
            scope: scope.clone(),
        };
        let state = self.graph.calls.entry(key).or_insert_with(|| {
            self.graph.changed = true;
            CallState::default()
        });
        state.returned.clone()
    }

    // References and projections share their owner's set of possible
    // callbacks. Writes may be observed by later iterations of a loop.
    fn root(&self, id: Id) -> Id {
        let call = self.graph.current.as_ref().unwrap();
        self.ready.functions()[&call.name]
            .loans
            .get(&id)
            .map_or(id, |(place, _)| place.root)
    }

    fn read(&self, env: &Locals, id: Id, ty: &Type) -> Values {
        let root = self.root(id);
        let mut values = env.get(&root).cloned().unwrap_or_else(|| unknown(ty));
        let call = self.graph.current.as_ref().unwrap();
        if let Some(writes) = self.graph.calls[call].writes.get(&root) {
            values.extend(writes.clone());
        }
        values
    }

    fn write(&mut self, id: Id, values: Values) {
        if !values.is_empty() {
            let root = self.root(id);
            let call = self.graph.current.as_ref().unwrap();
            let state = self.graph.calls.get_mut(call).unwrap();
            let writes = state.writes.entry(root).or_default();
            let n = writes.len();
            writes.extend(values);
            self.graph.changed |= n != writes.len();
        }
    }

    fn apply(&mut self, targets: &Values, args: &[Values], scope: &Scope) -> Values {
        let mut out = Values::new();
        for target in targets {
            // Even if the current row is unknown, a request may install an
            // answer map that changes a *later* stage of the enclosing handle.
            if matches!(target, Origin::Argument(..) | Origin::Unknown) {
                for key in scope.keys() {
                    let payload = self.ready.effect_operations()[key]
                        .0
                        .iter()
                        .map(unknown)
                        .collect();
                    self.perform(key, payload, scope);
                }
            }
            match target {
                Origin::Function(target) => {
                    let name = &target.name;
                    let mut inputs = if target.environment == 0 {
                        Vec::new()
                    } else {
                        self.captures[name][target.environment].clone()
                    };
                    inputs.extend_from_slice(args);
                    // A latent stage is applied to arbitrary future inputs.
                    let params = &self.ready.functions()[name].signature.params;
                    inputs.extend(params.iter().skip(inputs.len()).map(|p| unknown(&p.ty)));
                    out.extend(self.call(name, inputs, scope));
                }
                Origin::Resume(_) => {
                    // The handler's one-shot token delivers the supplied
                    // reply to perform. Deferred answer maps run separately.
                    if let Some(reply) = args.first() {
                        out.extend(reply.clone());
                    }
                }
                Origin::Argument(i, stage) => {
                    let mut row = EffectScheme::parameter(*i, *stage);
                    if !scope.is_empty() {
                        row.without(&scope.keys().cloned().collect());
                    }
                    self.graph.row.include(&row);
                    if *stage + 1 < self.cap {
                        out.insert(Origin::Argument(*i, stage + 1));
                    } else {
                        out.insert(Origin::Unknown);
                    }
                    if args.iter().any(|v| !v.is_empty()) {
                        // A higher-order formal may run or return its own
                        // arguments. Such a row has no first-order variable.
                        self.graph
                            .row
                            .include(&EffectScheme::any_callback(self.ready));
                        out.insert(Origin::Unknown);
                    }
                }
                Origin::Unknown => {
                    self.graph
                        .row
                        .include(&EffectScheme::any_callback(self.ready));
                    out.insert(Origin::Unknown);
                }
            }
        }
        out
    }

    fn perform(&mut self, key: &str, mut args: Vec<Values>, scope: &Scope) -> Values {
        let Some(clause) = scope.get(key) else {
            self.graph.row.custom.insert(key.to_owned());
            return unknown(&self.ready.effect_operations()[key].1);
        };
        args.push(Values::from([Origin::Resume(clause.clone())]));
        let target = Values::from([Origin::Function(clause.clone())]);
        let mut replies = Values::new();
        // Hide the entire group and all inner handlers while executing a
        // clause. The same operation can now reach an outer handler.
        for outer in self.graph.outer[clause].clone() {
            replies.extend(self.apply(&target, &args, &outer));
        }
        replies
    }

    fn handle(&mut self, keys: &str, args: &[Expr], env: &Locals, scope: &Scope) -> Values {
        let (body, clauses) = args.split_last().unwrap();
        let mut inner = scope.clone();
        let mut actions = Values::new();
        let single = if self.ready.effects.deferred && callable(&body.ty) {
            single_request(body)
        } else {
            None
        };
        let mut mandatory = false;
        for (key, clause) in keys.split(',').zip(clauses) {
            let targets = self.expr(clause, env, scope);
            let Some(Origin::Function(target)) = targets.first() else {
                unreachable!("lifted clause")
            };
            inner.insert(key.into(), target.clone());
            self.graph.changed |= self
                .graph
                .outer
                .entry(target.clone())
                .or_default()
                .insert(scope.clone());
            if single == Some(key) {
                mandatory = always_maps_answer(&self.ready.functions()[&target.name].body);
            }
            if let Some(after) = self
                .graph
                .after
                .get(target)
                .filter(|_| single.is_none_or(|k| k == key))
            {
                actions.extend(after.clone());
            }
        }
        let mut answer = self.expr(body, env, &inner);
        if single.is_some() {
            let mapped = self.apply(&actions, std::slice::from_ref(&answer), scope);
            if mandatory {
                return mapped;
            }
            answer.extend(mapped);
            return answer;
        }
        // A reachable clause may install zero or more answer maps. Closing
        // under their union covers every LIFO sequence, including a map
        // that returns a callback consumed by an earlier map.
        while !actions.is_empty() {
            let next = self.apply(&actions, std::slice::from_ref(&answer), scope);
            let n = answer.len();
            answer.extend(next);
            if answer.len() == n {
                break;
            }
        }
        answer
    }

    fn primitive(&mut self, op: &str, args: &[Expr], env: &Locals, scope: &Scope) -> Values {
        if let Some(keys) = op.strip_prefix("@handle:") {
            return self.handle(keys, args, env, scope);
        }
        let mut values: Vec<_> = args.iter().map(|arg| self.expr(arg, env, scope)).collect();
        if let Some(key) = op.strip_prefix("@perform:") {
            return self.perform(key, values, scope);
        }
        if op == "@after" {
            let callback = values.pop().unwrap();
            let call = self.graph.current.as_ref().unwrap();
            if let Some(Origin::Resume(target)) = call.args.last().and_then(Values::first) {
                let actions = self.graph.after.entry(target.clone()).or_default();
                let n = actions.len();
                actions.extend(callback);
                self.graph.changed |= n != actions.len();
            } else {
                // The lifted clause is being queried as an open definition.
                self.apply(&callback, &[], scope);
            }
            return values.pop().unwrap();
        }
        if let Some(effect) = HostEffect::from_name(op) {
            self.graph.row.operations.insert(effect);
        }
        if crate::RecordFormat::operation(op).is_some() {
            self.graph.row.operations.insert(HostEffect::ReadFile);
            self.apply(&values[1], &[Values::new()], scope);
        }
        if let Some(operation) = ListOp::from_name(op) {
            let item = &values[0];
            if operation == ListOp::Fold {
                let mut acc = values[1].clone();
                loop {
                    let step = self.apply(&values[2], &[acc.clone(), item.clone()], scope);
                    let n = acc.len();
                    acc.extend(step);
                    if acc.len() == n {
                        return acc;
                    }
                }
            }
            if operation.has_callback() {
                let mapped = self.apply(&values[1], std::slice::from_ref(item), scope);
                if operation == ListOp::Map {
                    return mapped;
                }
            }
            return item.clone();
        }
        values.into_iter().flatten().collect()
    }

    fn expr(&mut self, expr: &Expr, env: &Locals, scope: &Scope) -> Values {
        let values = match &expr.node {
            ExprNode::Literal(value) => {
                let mut out = Values::new();
                literal(value, &mut out);
                out
            }
            ExprNode::Function(name, _) => Values::from([Origin::Function(Target::named(name))]),
            ExprNode::Closure(name, cells) => {
                let actuals: Vec<_> = cells.iter().map(|c| self.expr(c, env, scope)).collect();
                Values::from([Origin::Function(self.closure(name, actuals))])
            }
            ExprNode::Place(place, _) => self.read(env, place.root, &expr.ty),
            ExprNode::Load(id) => self.read(env, *id, &expr.ty),
            ExprNode::Primitive(op, args) => self.primitive(op, args, env, scope),
            ExprNode::Call(name, _, args) => {
                let actuals = args
                    .iter()
                    .zip(&self.ready.functions()[name].signature.params)
                    .map(|(arg, p)| match arg {
                        Actual::Owned(arg) => self.expr(arg, env, scope),
                        Actual::Share(place) => self.read(env, place.root, &p.ty),
                        Actual::Reborrow(id) => self.read(env, *id, &p.ty),
                    })
                    .collect();
                self.call(name, actuals, scope)
            }
            ExprNode::Invoke(f, args) => {
                let targets = self.expr(f, env, scope);
                let args: Vec<_> = args.iter().map(|arg| self.expr(arg, env, scope)).collect();
                self.apply(&targets, &args, scope)
            }
            ExprNode::If(cond, yes, no) => {
                self.expr(cond, env, scope);
                let mut out = self.expr(yes, env, scope);
                out.extend(self.expr(no, env, scope));
                out
            }
            ExprNode::ForEach(id, seq, body) => {
                let mut locals = env.clone();
                locals.insert(*id, self.expr(seq, env, scope));
                self.expr(body, &locals, scope);
                Values::new()
            }
            ExprNode::Block(statements, last) => {
                let mut locals = env.clone();
                for stmt in statements {
                    match stmt {
                        Stmt::Bind(id, _, _, arg) | Stmt::BindOk(id, arg) => {
                            let value = self.expr(arg, &locals, scope);
                            locals.insert(*id, value);
                        }
                        Stmt::Assign(place, arg) | Stmt::Replace(place, arg) => {
                            let value = self.expr(arg, &locals, scope);
                            self.write(place.root, value);
                        }
                        Stmt::Write(id, arg) => {
                            let value = self.expr(arg, &locals, scope);
                            self.write(*id, value);
                        }
                        Stmt::Drop(arg) => {
                            self.expr(arg, &locals, scope);
                        }
                        Stmt::Touch(_) | Stmt::Borrow { .. } => {}
                    }
                }
                self.expr(last, &locals, scope)
            }
            ExprNode::Match(subject, arms) => {
                let payload = match subject {
                    crate::Scrutinee::Outcome(value) | crate::Scrutinee::Owned(value) => {
                        self.expr(value, env, scope)
                    }
                    crate::Scrutinee::Shared(_) => Values::new(),
                };
                let mut out = Values::new();
                for arm in arms {
                    let mut locals = env.clone();
                    for id in &arm.binders {
                        locals.insert(*id, payload.clone());
                    }
                    out.extend(self.expr(&arm.expr, &locals, scope));
                }
                out
            }
        };
        if callable(&expr.ty) {
            values
        } else {
            Values::new()
        }
    }

    fn stage(&mut self, targets: &Values, actuals: &[Values]) -> Option<(EffectScheme, Values)> {
        self.graph = Graph::default();
        // Recursive closures and handlers use finite sets of origins and
        // scopes. Limit specialization on adversarial inputs and widen
        // all remaining stages instead of returning an incomplete row.
        let mut budget = 65_536usize;
        loop {
            self.graph.changed = false;
            let result = self.apply(targets, actuals, &Scope::new());
            budget = budget.checked_sub(self.graph.calls.len())?;
            let pending: Vec<_> = self.graph.calls.keys().cloned().collect();
            for call in pending {
                let function = &self.ready.functions()[&call.name];
                let env = function
                    .signature
                    .params
                    .iter()
                    .zip(&call.args)
                    .map(|(param, value)| (param.id, value.clone()))
                    .collect();
                self.graph.current = Some(call.clone());
                let returned = self.expr(&function.body, &env, &call.scope);
                let values = &mut self.graph.calls.get_mut(&call).unwrap().returned;
                let n = values.len();
                values.extend(returned);
                self.graph.changed |= n != values.len();
            }
            if !self.graph.changed {
                return Some((std::mem::take(&mut self.graph.row), result));
            }
        }
    }
}

pub(super) fn infer(ready: &Ready, cap: usize) -> BTreeMap<String, Vec<EffectScheme>> {
    ready
        .functions()
        .iter()
        .map(|(name, function)| {
            let sig = &function.signature;
            let mut solver = Solver {
                ready,
                cap,
                captures: BTreeMap::new(),
                graph: Graph::default(),
            };
            let mut targets = Values::from([Origin::Function(Target::named(name))]);
            let mut args: Vec<_> = sig
                .params
                .iter()
                .enumerate()
                .map(|(i, p)| {
                    if callable(&p.ty) {
                        Values::from([Origin::Argument(i, 0)])
                    } else {
                        Values::new()
                    }
                })
                .collect();
            let count = 1 + sig.result.callback_depth();
            let mut rows = Vec::with_capacity(count);
            while rows.len() < count {
                let Some((row, result)) = solver.stage(&targets, &args) else {
                    rows.resize(count, EffectScheme::any_callback(ready));
                    break;
                };
                rows.push(row);
                targets = result;
                args.clear();
            }
            (name.clone(), rows)
        })
        .collect()
}
