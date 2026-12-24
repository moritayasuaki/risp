//! Immediate host effects and latent effects of function values in the result.
//! Both may depend on the callback values contained in a formal argument.
use crate::{Actual, Expr, ExprNode, Function, HostEffect, Id, ListOp, Ready, Stmt, Type, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct EffectScheme {
    /// Fully qualified requests not discharged by the current dynamic scope.
    pub custom: BTreeSet<String>,
    pub operations: BTreeSet<HostEffect>,
    /// Zero-based positions in the original argument list.
    pub parameters: BTreeSet<usize>,
    /// (argument position, number of prior calls) for callbacks obtained from an argument.
    /// Stored stages are positive. Stage zero is represented by `parameters`.
    pub returned_parameters: BTreeSet<(usize, usize)>,
    /// Operations handled around a callback invocation, scoped to its row variable.
    pub excluded: BTreeMap<(usize, usize), BTreeSet<String>>,
}

impl fmt::Display for EffectScheme {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let names = self.operations.iter().map(|op| op.name().to_owned());
        let families = self
            .custom
            .iter()
            .map(|key| key.split_once('.').unwrap().0)
            .collect::<BTreeSet<_>>();
        let variables: BTreeSet<_> = self.variables().collect();
        let variables = variables.into_iter().map(|(i, stage)| {
            let row = match stage {
                0 => format!("(row {i})"),
                _ => format!("(row {i} {stage})"),
            };
            match self.excluded.get(&(i, stage)) {
                Some(ops) => format!(
                    "(without {row} {})",
                    ops.iter().cloned().collect::<Vec<_>>().join(" ")
                ),
                None => row,
            }
        });
        write!(
            f,
            "({})",
            names
                .chain(families.into_iter().map(str::to_owned))
                .chain(variables)
                .collect::<Vec<_>>()
                .join(" ")
        )
    }
}

impl EffectScheme {
    fn concrete(operations: &BTreeSet<HostEffect>) -> Self {
        Self {
            operations: operations.clone(),
            ..Self::default()
        }
    }

    fn parameter(i: usize, stage: usize) -> Self {
        let mut row = Self::default();
        if stage == 0 {
            row.parameters.insert(i);
        } else {
            row.returned_parameters.insert((i, stage));
        }
        row
    }

    fn variables(&self) -> impl Iterator<Item = (usize, usize)> + '_ {
        self.parameters
            .iter()
            .map(|&i| (i, 0))
            .chain(self.returned_parameters.iter().copied())
    }

    fn any_callback(ready: &Ready) -> Self {
        use HostEffect::*;
        let mut row = Self::concrete(&BTreeSet::from([
            Print,
            Eprint,
            ReadLine,
            NextLine,
            ReadFile,
            WriteFile,
            SignalPending,
            ListDir,
            EnvGet,
            RunProcess,
            CopyFile,
            RenamePath,
            RemoveFile,
            MakeDir,
            RemoveDir,
            Glob,
            ReadFileBytes,
            WriteFileBytes,
            ReadStdinBytes,
            WriteStdoutBytes,
            WriteStderrBytes,
            RunPipeline,
            PipelineBytes,
            FileInfo,
            UnixTime,
            SleepMs,
            AppendFile,
            TempFile,
            RunProcessWith,
            PathWithin,
            ReplaceCopy,
        ]));
        row.custom.extend(ready.effect_operations().keys().cloned());
        row
    }

    fn without(&mut self, keys: &BTreeSet<String>) {
        self.custom.retain(|op| !keys.contains(op));
        for variable in self.variables().collect::<Vec<_>>() {
            self.excluded
                .entry(variable)
                .or_default()
                .extend(keys.iter().cloned());
        }
    }

    fn can_request(&self, op: &str) -> bool {
        self.custom.contains(op)
            || self
                .variables()
                .any(|v| !self.excluded.get(&v).is_some_and(|set| set.contains(op)))
    }

    fn include(&mut self, other: &Self) {
        self.operations.extend(&other.operations);
        self.custom.extend(other.custom.iter().cloned());
        // If a callback runs on two paths, only an operation handled on both
        // paths is excluded from the union.
        if !self.excluded.is_empty() || !other.excluded.is_empty() {
            for v in other.variables() {
                if self.variables().any(|old| old == v) {
                    if let Some(ops) = self.excluded.get_mut(&v) {
                        ops.retain(|op| other.excluded.get(&v).is_some_and(|s| s.contains(op)));
                        if ops.is_empty() {
                            self.excluded.remove(&v);
                        }
                    }
                } else if let Some(ops) = other.excluded.get(&v) {
                    self.excluded.insert(v, ops.clone());
                }
            }
        }
        self.parameters.extend(&other.parameters);
        self.returned_parameters.extend(&other.returned_parameters);
    }

    fn include_actual(&mut self, template: &Self, v: (usize, usize), actual: &Self) {
        if let Some(hidden) = template.excluded.get(&v) {
            let mut scoped = actual.clone();
            scoped.without(hidden);
            self.include(&scoped);
        } else {
            self.include(actual);
        }
    }

    fn instantiate(&self, args: &[Summary]) -> Self {
        let mut row = Self::concrete(&self.operations);
        row.custom.clone_from(&self.custom);
        for (i, stage) in self.variables() {
            row.include_actual(self, (i, stage), &args[i].returned[stage]);
        }
        row
    }
}

/// `run` bounds this evaluation; `returned[k]` bounds the invocation of a
/// function in the resulting value after k intervening calls.
#[derive(Clone, PartialEq, Eq)]
struct Summary {
    run: EffectScheme,
    returned: Vec<EffectScheme>,
}

impl Summary {
    fn empty(cap: usize) -> Self {
        Self {
            run: EffectScheme::default(),
            returned: vec![EffectScheme::default(); cap],
        }
    }

    fn stages(&self) -> impl Iterator<Item = &EffectScheme> {
        std::iter::once(&self.run).chain(&self.returned)
    }
}

impl Type {
    /// The longest chain of callbacks accessible through a value of this type.
    pub fn callback_depth(&self) -> usize {
        match self {
            Self::Fn(_, result) | Self::Cont(_, result) => 1 + result.callback_depth(),
            Self::List(t) | Self::Map(t) | Self::Outcome(t) => t.callback_depth(),
            Self::Pair(left, right) => left.callback_depth().max(right.callback_depth()),
            _ => 0,
        }
    }
}

fn include_returned(into: &mut [EffectScheme], from: &[EffectScheme]) {
    for (dest, source) in into.iter_mut().zip(from) {
        dest.include(source);
    }
}

type Table = BTreeMap<String, Summary>;
type Env = BTreeMap<Id, Vec<EffectScheme>>;
type PointerRows = BTreeMap<String, Vec<EffectScheme>>;

struct Analysis<'a> {
    cap: usize,
    ready: &'a Ready,
    known: &'a Table,
    pointers: &'a PointerRows,
    templates: &'a Table,
}

impl Analysis<'_> {
    fn direct_call(&self, name: &str, actuals: &[Summary]) -> Summary {
        let callee = &self.known[name];
        let mut run = callee.run.instantiate(actuals);
        for actual in actuals {
            run.include(&actual.run);
        }
        Summary {
            run,
            returned: callee
                .returned
                .iter()
                .map(|row| row.instantiate(actuals))
                .collect(),
        }
    }

    /// Apply a callback to values already produced. A known function or inline
    /// closure specializes its formal rows to the captured values, element and
    /// accumulator. An indirect callback consumes one latent stage.
    fn list_call(
        &self,
        callback: &Expr,
        profile: &Summary,
        args: &[Summary],
        env: &Env,
    ) -> Option<Summary> {
        match &callback.node {
            ExprNode::Function(name, _) => Some(self.direct_call(name, args)),
            ExprNode::Closure(name, captures) => {
                let mut actuals = Vec::with_capacity(captures.len() + args.len());
                for capture in captures {
                    let mut cell = self.expr(capture, env)?;
                    cell.run = EffectScheme::default();
                    actuals.push(cell);
                }
                actuals.extend_from_slice(args);
                Some(self.direct_call(name, &actuals))
            }
            _ => Some(Summary {
                run: profile.returned[0].clone(),
                returned: profile
                    .returned
                    .iter()
                    .skip(1)
                    .cloned()
                    .chain(std::iter::once(EffectScheme::any_callback(self.ready)))
                    .collect(),
            }),
        }
    }

    fn list(&self, op: ListOp, args: &[Expr], env: &Env) -> Option<Summary> {
        let mut item = self.expr(&args[0], env)?;
        let mut run = std::mem::take(&mut item.run);
        if op == ListOp::Sort {
            return Some(Summary {
                run,
                returned: item.returned,
            });
        }
        let callback = args.last()?;
        let profile = self.expr(callback, env)?;
        run.include(&profile.run);
        if op == ListOp::Fold {
            let mut acc = self.expr(&args[1], env)?;
            run.include(&std::mem::take(&mut acc.run));
            // Any step may produce the accumulator for the next call. Join
            // until all reachable callback origins and stages are accounted for.
            loop {
                let next = self.list_call(callback, &profile, &[acc.clone(), item.clone()], env)?;
                run.include(&next.run);
                let previous = acc.returned.clone();
                include_returned(&mut acc.returned, &next.returned);
                if acc.returned == previous {
                    break;
                }
            }
            return Some(Summary {
                run,
                returned: acc.returned,
            });
        }
        let step = self.list_call(callback, &profile, std::slice::from_ref(&item), env)?;
        run.include(&step.run);
        let returned = if op == ListOp::Map {
            step.returned
        } else {
            item.returned
        };
        Some(Summary { run, returned })
    }

    fn include_value(&self, rows: &mut [EffectScheme], value: &Value) {
        match value {
            Value::Function(name) => self.include_pointer(rows, name),
            Value::Success(v) => self.include_value(rows, v),
            Value::List(xs) => xs.iter().for_each(|v| self.include_value(rows, v)),
            Value::Map(xs) => xs.values().for_each(|v| self.include_value(rows, v)),
            Value::Pair(left, right) => {
                self.include_value(rows, left);
                self.include_value(rows, right);
            }
            _ => {}
        }
    }

    fn include_pointer(&self, rows: &mut [EffectScheme], name: &str) {
        for (row, bound) in rows.iter_mut().zip(&self.pointers[name]) {
            row.include(bound);
        }
    }

    // None requests the existing closed-module bound for a function containing
    // references or mutation. Its result may contain any module callback.
    fn expr(&self, expr: &Expr, env: &Env) -> Option<Summary> {
        let mut result = Summary::empty(self.cap);
        match &expr.node {
            ExprNode::Literal(value) => self.include_value(&mut result.returned, value),
            ExprNode::Function(name, _) => self.include_pointer(&mut result.returned, name),
            ExprNode::Closure(name, cells) => {
                let captured = cells
                    .iter()
                    .map(|cell| self.expr(cell, env))
                    .collect::<Option<Vec<_>>>()?;
                for cell in &captured {
                    result.run.include(&cell.run);
                }
                for (index, (dest, row)) in result
                    .returned
                    .iter_mut()
                    .zip(self.templates[name].stages())
                    .enumerate()
                {
                    dest.operations.extend(&row.operations);
                    dest.custom.extend(row.custom.iter().cloned());
                    for (i, stage) in row.variables() {
                        match captured.get(i) {
                            Some(cell) => {
                                dest.include_actual(row, (i, stage), &cell.returned[stage])
                            }
                            // A CPS handler's future arguments come from this
                            // image. Its unconditional stage bound also covers
                            // every possible instantiation of those arguments.
                            None if expr.ty.takes_continuation() => {
                                dest.include(&self.pointers[name][index])
                            }
                            None => {
                                let mut upper = EffectScheme::any_callback(self.ready);
                                upper.custom.clone_from(&self.pointers[name][index].custom);
                                dest.include_actual(row, (i, stage), &upper);
                            }
                        }
                    }
                }
            }
            ExprNode::Place(place, _) => {
                // Either projection may contain a callback originating in the pair.
                result.returned = env.get(&place.root)?.clone();
            }
            ExprNode::Primitive(op, args) => {
                if let Some(keys) = op.strip_prefix("@handle:") {
                    let (body, clauses) = args.split_last()?;
                    let mut value = self.expr(body, env)?;
                    // Remove only immediate requests. A returned function runs
                    // at its call site, outside this handler's dynamic extent.
                    let original = value.run.clone();
                    let keys: Vec<_> = keys.split(',').collect();
                    value
                        .run
                        .without(&keys.iter().map(|key| key.to_string()).collect());
                    for (key, clause) in keys.into_iter().zip(clauses) {
                        if original.can_request(key) {
                            let Type::Fn(params, _) = &clause.ty else {
                                return None;
                            };
                            // Payloads are data. The fresh resumption returns
                            // its argument to the waiting stack without I/O.
                            let actuals = vec![Summary::empty(self.cap); params.len()];
                            let call =
                                self.list_call(clause, &Summary::empty(self.cap), &actuals, env)?;
                            value.run.include(&call.run);
                        }
                    }
                    return Some(value);
                }
                if let Some(key) = op.strip_prefix("@perform:") {
                    result.run.custom.insert(key.to_owned());
                }
                if let Some(operation) = ListOp::from_name(op) {
                    return self.list(operation, args, env);
                }
                let streaming = crate::RecordFormat::operation(op).is_some();
                if streaming {
                    result.run.operations.insert(HostEffect::ReadFile);
                }
                for (index, arg) in args.iter().enumerate() {
                    let operand = self.expr(arg, env)?;
                    if streaming && index == 1 {
                        result.run.include(&operand.returned[0]);
                    }
                    result.run.include(&operand.run);
                    if matches!(
                        op.as_str(),
                        "#success"
                            | "#tagged"
                            | "#checked"
                            | "pair"
                            | "list"
                            | "list-push"
                            | "map-put"
                            | "map-get-or"
                            | "list-get-or"
                    ) {
                        include_returned(&mut result.returned, &operand.returned);
                    }
                }
                if let Some(op) = HostEffect::from_name(op) {
                    result.run.operations.insert(op);
                }
            }
            ExprNode::ForEach(id, seq, body) => {
                let values = self.expr(seq, env)?;
                let mut scope = env.clone();
                scope.insert(*id, values.returned);
                result.run = values.run;
                result.run.include(&self.expr(body, &scope)?.run);
            }
            ExprNode::If(condition, yes, no) => {
                result.run = self.expr(condition, env)?.run;
                for branch in [yes, no] {
                    let branch = self.expr(branch, env)?;
                    result.run.include(&branch.run);
                    include_returned(&mut result.returned, &branch.returned);
                }
            }
            ExprNode::Block(statements, last) => {
                let mut scope = env.clone();
                for stmt in statements {
                    match stmt {
                        Stmt::Bind(id, _, _, value) | Stmt::BindOk(id, value) => {
                            let binding = self.expr(value, &scope)?;
                            result.run.include(&binding.run);
                            scope.insert(*id, binding.returned);
                        }
                        Stmt::Drop(value) => result.run.include(&self.expr(value, &scope)?.run),
                        // Changes to first-order data cannot change a callback's
                        // origin. Still visit the RHS under its dynamic handlers.
                        Stmt::Assign(_, value)
                        | Stmt::Replace(_, value)
                        | Stmt::Write(_, value)
                            if value.ty.ground() && value.ty.callback_depth() == 0 =>
                        {
                            result.run.include(&self.expr(value, &scope)?.run);
                        }
                        Stmt::Touch(_) | Stmt::Borrow { .. } => {}
                        _ => return None,
                    }
                }
                let tail = self.expr(last, &scope)?;
                result.run.include(&tail.run);
                result.returned = tail.returned;
            }
            ExprNode::Call(name, _, args) => {
                let mut actuals = Vec::with_capacity(args.len());
                for arg in args {
                    actuals.push(match arg {
                        Actual::Owned(value) => self.expr(value, env)?,
                        // A reference is evaluated without a host call. The
                        // referent may include any callback in the image.
                        Actual::Share(_) | Actual::Reborrow(_) => Summary {
                            run: EffectScheme::default(),
                            returned: vec![EffectScheme::any_callback(self.ready); self.cap],
                        },
                    });
                }
                result = self.direct_call(name, &actuals);
            }
            ExprNode::Invoke(f, args) => {
                if let ExprNode::Function(name, _) = &f.node {
                    let actuals = args
                        .iter()
                        .map(|arg| self.expr(arg, env))
                        .collect::<Option<Vec<_>>>()?;
                    return Some(self.direct_call(name, &actuals));
                }
                let callee = self.expr(f, env)?;
                result.run = callee.run;
                let mut later = callee.returned.into_iter();
                result.run.include(
                    &later
                        .next()
                        .expect("module tracks at least one callback stage"),
                );
                // Calling the function consumes exactly one stage. The last
                // entry bounds a stage beyond the module's tracked depth.
                result.returned = later
                    .chain(std::iter::once(EffectScheme::any_callback(self.ready)))
                    .collect();
                for arg in args {
                    let value = self.expr(arg, env)?;
                    result.run.include(&value.run);
                    if f.ty.takes_continuation() {
                        if matches!(arg.ty, Type::Cont(..)) {
                            // A normal CPS path returns through this token.
                            // Its first stage runs now; subsequent stages
                            // describe callbacks in the answer.
                            result.run.include(&value.returned[0]);
                            for (stage, row) in result.returned.iter_mut().zip(&value.returned[1..])
                            {
                                stage.include(row);
                            }
                        } else {
                            // The dynamically selected handler can call or
                            // pass on ordinary callbacks from its arguments.
                            for row in value.returned.iter().take(arg.ty.callback_depth()) {
                                result.run.include(row);
                                for stage in &mut result.returned {
                                    stage.include(row);
                                }
                            }
                        }
                    }
                }
            }
            ExprNode::Match(crate::Scrutinee::Outcome(value), arms) => {
                let input = self.expr(value, env)?;
                result.run = input.run;
                for (i, arm) in arms.iter().enumerate() {
                    let mut scope = env.clone();
                    scope.insert(
                        arm.binders[0],
                        if i == 0 {
                            input.returned.clone()
                        } else {
                            vec![EffectScheme::default(); self.cap]
                        },
                    );
                    let branch = self.expr(&arm.expr, &scope)?;
                    result.run.include(&branch.run);
                    include_returned(&mut result.returned, &branch.returned);
                }
            }
            ExprNode::Load(_) if expr.ty.ground() && expr.ty.callback_depth() == 0 => {}
            ExprNode::Load(_) => return None,
            ExprNode::Match(subject, arms) => {
                if let crate::Scrutinee::Owned(value) = subject {
                    result.run = self.expr(value, env)?.run;
                }
                for arm in arms {
                    let mut scope = env.clone();
                    for id in &arm.binders {
                        scope.insert(*id, vec![EffectScheme::default(); self.cap]);
                    }
                    let branch = self.expr(&arm.expr, &scope)?;
                    result.run.include(&branch.run);
                    include_returned(&mut result.returned, &branch.returned);
                }
            }
        }
        Some(result)
    }

    fn function(&self, name: &str, function: &Function) -> Summary {
        let env = function
            .signature
            .params
            .iter()
            .enumerate()
            .map(|(i, param)| {
                (
                    param.id,
                    (0..self.cap)
                        .map(|k| EffectScheme::parameter(i, k))
                        .collect(),
                )
            })
            .collect();
        self.expr(&function.body, &env).unwrap_or_else(|| Summary {
            run: EffectScheme {
                custom: self
                    .ready
                    .effects
                    .requests
                    .get(name)
                    .cloned()
                    .unwrap_or_default(),
                ..EffectScheme::concrete(&self.ready.effects.rows[name])
            },
            returned: vec![EffectScheme::any_callback(self.ready); self.cap],
        })
    }
}

fn solve<'a>(
    ready: &'a Ready,
    pointers: &PointerRows,
    templates: &Table,
    cap: usize,
    known: &mut Table,
    affected: &BTreeSet<&'a str>,
) {
    let functions = ready.functions();
    // Reset the whole affected region to bottom. Recursive cycles could
    // otherwise retain facts justified only by an earlier, wider pointer bound.
    for &name in affected {
        *known.get_mut(name).expect("prepared function") = Summary::empty(cap);
    }
    let mut pending = affected.clone();
    while let Some(name) = pending.pop_first() {
        let analysis = Analysis {
            cap,
            ready,
            known,
            pointers,
            templates,
        };
        let summary = analysis.function(name, &functions[name]);
        let previous = known.get_mut(name).expect("prepared function");
        if *previous != summary {
            *previous = summary;
            if let Some(callers) = ready.effects.callers.get(name) {
                pending.extend(callers.iter().map(String::as_str));
            }
        }
    }
}

/// Equations outside this set use exactly the same pointer bounds and callee
/// summaries as in the preceding round.
fn affected_by<'a>(ready: &'a Ready, narrower: &[&str]) -> BTreeSet<&'a str> {
    let mut pending = Vec::new();
    for &name in narrower {
        if let Some(users) = ready.effects.address_users.get(name) {
            pending.extend(users.iter().map(String::as_str));
        }
    }
    let mut affected = BTreeSet::new();
    while let Some(name) = pending.pop() {
        if affected.insert(name) {
            if let Some(callers) = ready.effects.callers.get(name) {
                pending.extend(callers.iter().map(String::as_str));
            }
        }
    }
    affected
}

pub(crate) fn infer(ready: &Ready) -> BTreeMap<String, Vec<EffectScheme>> {
    // A function item adds one stage to the chain accessible from its result,
    // even when a program only stores that item in a local before using it.
    let cap = ready
        .functions()
        .values()
        .map(|f| {
            let sig = &f.signature;
            sig.params
                .iter()
                .map(|p| p.ty.callback_depth())
                .fold(1 + sig.result.callback_depth(), usize::max)
        })
        .max()
        .unwrap_or(1);
    // A callback supplied by a request or reply must be specialized at the
    // nearest handler, even across calls. A deferred action similarly consumes
    // the answer of the enclosing body, which may itself be a callback.
    // A recursive indirect call can join a named function and a closure.
    // Track the captured cells with the selected target, so the initial
    // upper bound for an unknown callback doesn't persist around the cycle.
    if ready.effects.deferred
        || (ready.effects.indirect_closures && !ready.effect_operations().is_empty())
        || ready.effect_operations().values().any(|(inputs, output)| {
            output.callback_depth() != 0 || inputs.iter().any(|ty| ty.callback_depth() != 0)
        })
    {
        return handlers::infer(ready, cap);
    }
    let mut table = ready
        .functions()
        .keys()
        .map(|name| (name.clone(), Summary::empty(cap)))
        .collect();
    let mut affected: BTreeSet<_> = ready.functions().keys().map(String::as_str).collect();
    let top = EffectScheme::any_callback(ready);
    let mut pointers: PointerRows = ready
        .effects
        .rows
        .iter()
        .map(|(name, run)| {
            let mut stages = vec![top.clone(); cap];
            stages[0].operations = run.clone();
            stages[0].custom = ready
                .effects
                .requests
                .get(name)
                .cloned()
                .unwrap_or_default();
            (name.clone(), stages)
        })
        .collect();
    let mut templates = Table::new();
    if ready.uses_closures() {
        let any = top.clone();
        for name in ready.effects.address_users.keys() {
            templates.insert(
                name.clone(),
                Summary {
                    run: any.clone(),
                    returned: vec![any.clone(); cap],
                },
            );
        }
    }
    // The previous round's checked function profile specializes the cells saved
    // by each closure. Keep it fixed while computing the current call equations.
    let mut rounds = ready.functions().len() * cap * (top.operations.len() + top.custom.len())
        + ready.functions().len()
        + 1;
    while !affected.is_empty() {
        solve(ready, &pointers, &templates, cap, &mut table, &affected);
        if rounds == 0 {
            break;
        }
        rounds -= 1;
        let mut narrower = Vec::new();
        for &name in &affected {
            let mut changed = false;
            let bounds = pointers.get_mut(name).expect("prepared function");
            for (bound, row) in bounds.iter_mut().zip(table[name].stages()) {
                // Callbacks can perform any host operation. Custom operations
                // masked on every path can still be removed from an open row.
                let before = bound.operations.len() + bound.custom.len();
                if row.parameters.is_empty() && row.returned_parameters.is_empty() {
                    bound.operations.retain(|op| row.operations.contains(op));
                }
                bound.custom.retain(|op| row.can_request(op));
                changed |= bound.operations.len() + bound.custom.len() != before;
            }
            if let Some(previous) = templates.get_mut(name) {
                if *previous != table[name] {
                    previous.clone_from(&table[name]);
                    changed = true;
                }
            }
            if changed {
                narrower.push(name);
            }
        }
        affected = affected_by(ready, &narrower);
    }
    table
        .into_iter()
        .map(|(name, summary)| {
            let depth = ready.functions()[&name].signature.result.callback_depth();
            let stages = std::iter::once(summary.run)
                .chain(summary.returned)
                .take(depth + 1)
                .collect();
            (name, stages)
        })
        .collect()
}

mod handlers;
