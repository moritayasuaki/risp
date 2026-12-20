//! Closed-module effect summary. LF replay can follow calls and function
//! pointers, so looking only for host primitives in the entry body is insufficient.
use crate::{Actual, Expr, ExprNode, Function, Scrutinee, Stmt, Type, Value, View};
use std::collections::{BTreeMap, BTreeSet};

/// A host request that a function may issue, directly or through a callee.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum HostEffect {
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
}

impl HostEffect {
    pub fn name(self) -> &'static str {
        match self {
            Self::Print => "print",
            Self::Eprint => "eprint",
            Self::ReadLine => "read-line",
            Self::NextLine => "next-line",
            Self::ReadFile => "read-file",
            Self::WriteFile => "write-file",
            Self::SignalPending => "signal-pending",
            Self::ListDir => "list-dir",
            Self::EnvGet => "env-get",
            Self::RunProcess => "run-process",
            Self::CopyFile => "copy-file",
            Self::RenamePath => "rename-path",
            Self::RemoveFile => "remove-file",
            Self::MakeDir => "make-dir",
            Self::RemoveDir => "remove-dir",
            Self::Glob => "glob",
            Self::ReadFileBytes => "read-file-bytes",
            Self::WriteFileBytes => "write-file-bytes",
            Self::ReadStdinBytes => "read-stdin-bytes",
            Self::WriteStdoutBytes => "write-stdout-bytes",
            Self::WriteStderrBytes => "write-stderr-bytes",
            Self::RunPipeline => "run-pipeline",
            Self::PipelineBytes => "pipeline-bytes",
            Self::FileInfo => "file-info",
            Self::UnixTime => "unix-time",
            Self::SleepMs => "sleep-ms",
            Self::AppendFile => "append-file",
            Self::TempFile => "temp-file",
            Self::RunProcessWith => "run-process-with",
            Self::PathWithin => "path-within",
            Self::ReplaceCopy => "replace-copy",
        }
    }

    pub fn from_name(name: &str) -> Option<Self> {
        Some(match name.strip_prefix("try-").unwrap_or(name) {
            "print" => Self::Print,
            "eprint" => Self::Eprint,
            "read-line" => Self::ReadLine,
            "next-line" => Self::NextLine,
            "read-file" => Self::ReadFile,
            "write-file" => Self::WriteFile,
            "signal-pending" => Self::SignalPending,
            "list-dir" => Self::ListDir,
            "env-get" => Self::EnvGet,
            "run-process" | "http-transport" | "sqlite-transport" => Self::RunProcess,
            "copy-file" => Self::CopyFile,
            "rename-path" => Self::RenamePath,
            "remove-file" => Self::RemoveFile,
            "make-dir" => Self::MakeDir,
            "remove-dir" => Self::RemoveDir,
            "glob" => Self::Glob,
            "read-file-bytes" => Self::ReadFileBytes,
            "write-file-bytes" => Self::WriteFileBytes,
            "read-stdin-bytes" => Self::ReadStdinBytes,
            "write-stdout-bytes" => Self::WriteStdoutBytes,
            "write-stderr-bytes" => Self::WriteStderrBytes,
            "run-pipeline" => Self::RunPipeline,
            "pipeline-bytes" => Self::PipelineBytes,
            "file-info" => Self::FileInfo,
            "unix-time" => Self::UnixTime,
            "sleep-ms" => Self::SleepMs,
            "append-file" => Self::AppendFile,
            "temp-file" => Self::TempFile,
            "run-process-with" => Self::RunProcessWith,
            "path-within" => Self::PathWithin,
            "replace-copy" => Self::ReplaceCopy,
            _ => return None,
        })
    }
}

impl Type {
    pub fn contains_collection(&self) -> bool {
        match self {
            Self::List(_) | Self::Map(_) => true,
            Self::Outcome(v) => v.contains_collection(),
            Self::Pair(a, b) | Self::Cont(a, b) => {
                a.contains_collection() || b.contains_collection()
            }
            Self::Fn(ps, r) => r.contains_collection() || ps.iter().any(Self::contains_collection),
            _ => false,
        }
    }
    fn contains_string(&self) -> bool {
        match self {
            Self::String | Self::Json | Self::Bytes | Self::Outcome(_) => true,
            Self::Pair(a, b) | Self::Cont(a, b) => a.contains_string() || b.contains_string(),
            Self::Fn(args, res) => res.contains_string() || args.iter().any(Self::contains_string),
            _ => false,
        }
    }
}

#[derive(Default)]
struct Body<'a> {
    libraries: BTreeSet<crate::ScriptLibrary>,
    strings: bool,
    numeric: bool,
    formats: bool,
    collections: bool,
    closures: bool,
    captures_callback_env: bool,
    continuations: bool,
    deferred: bool,
    io: BTreeSet<HostEffect>,
    requests: BTreeSet<&'a str>,
    indirect: bool,
    calls: BTreeSet<&'a str>,
    pointers: BTreeSet<&'a str>,
}

impl<'a> Body<'a> {
    fn literal(&mut self, value: &'a Value) {
        match value {
            Value::Function(name) => {
                self.pointers.insert(name);
            }
            Value::Success(v) => self.literal(v),
            Value::List(vs) => vs.iter().for_each(|v| self.literal(v)),
            Value::Map(vs) => vs.values().for_each(|v| self.literal(v)),
            Value::Pair(left, right) => {
                self.literal(left);
                self.literal(right);
            }
            _ => {}
        }
    }

    fn include_type(&mut self, ty: &Type) {
        self.continuations |= ty.contains_continuation();
        self.strings |= ty.contains_string();
        self.numeric |= ty.contains_numeric_extension();
        self.formats |= ty.contains_json();
        self.collections |= ty.contains_collection();
    }

    fn visit(&mut self, expr: &'a Expr) {
        self.include_type(&expr.ty);
        match &expr.node {
            ExprNode::Primitive(op, args) => {
                if let Some(key) = op.strip_prefix("@perform:") {
                    self.requests.insert(key);
                }
                if op.starts_with("@perform:") || op.starts_with("@handle:") {
                    self.continuations = true;
                    self.closures = true;
                    if op.starts_with("@handle:") {
                        for clause in &args[..args.len() - 1] {
                            if let ExprNode::Function(name, _) | ExprNode::Closure(name, _) =
                                &clause.node
                            {
                                self.calls.insert(name);
                            }
                        }
                    }
                }
                self.deferred |= op == "@after";
                if op == "@after"
                    || crate::ListOp::from_name(op).is_some_and(crate::ListOp::has_callback)
                {
                    if let Some(Expr {
                        node: ExprNode::Function(name, _) | ExprNode::Closure(name, _),
                        ..
                    }) = args.last()
                    {
                        self.calls.insert(name);
                    } else {
                        self.indirect = true;
                    }
                }
                if crate::RecordFormat::operation(op).is_some() {
                    self.io.insert(HostEffect::ReadFile);
                    self.indirect = true;
                    self.formats = true;
                }
                self.formats |= crate::is_format_op(op);
                self.libraries.extend(crate::script_library(op));
                if let Some(effect) = HostEffect::from_name(op) {
                    self.io.insert(effect);
                }
                for arg in args {
                    self.visit(arg);
                }
            }
            ExprNode::If(c, yes, no) => {
                self.visit(c);
                self.visit(yes);
                self.visit(no);
            }
            ExprNode::ForEach(_, seq, body) => {
                self.visit(seq);
                self.visit(body);
            }
            ExprNode::Block(statements, result) => {
                for stmt in statements {
                    match stmt {
                        Stmt::Bind(_, _, _, e)
                        | Stmt::BindOk(_, e)
                        | Stmt::Assign(_, e)
                        | Stmt::Replace(_, e)
                        | Stmt::Write(_, e)
                        | Stmt::Drop(e) => self.visit(e),
                        Stmt::Borrow { .. } | Stmt::Touch(_) => {}
                    }
                }
                self.visit(result);
            }
            ExprNode::Call(name, ts, args) => {
                self.calls.insert(name);
                for ty in ts {
                    self.include_type(ty);
                }
                for arg in args {
                    if let Actual::Owned(value) = arg {
                        self.visit(value);
                    }
                }
            }
            ExprNode::Closure(name, saved) => {
                self.closures = true;
                self.captures_callback_env |= !saved.is_empty() && !expr.ty.takes_continuation();
                self.pointers.insert(name);
                for value in saved {
                    self.visit(value)
                }
            }
            ExprNode::Function(name, ts) => {
                self.pointers.insert(name);
                for ty in ts {
                    self.include_type(ty);
                }
            }
            ExprNode::Invoke(f, args) => {
                self.indirect = true;
                // Polymorphic inference specializes this call with its actuals.
                if let ExprNode::Function(name, _) = &f.node {
                    self.calls.insert(name);
                }
                self.visit(f);
                for arg in args {
                    self.visit(arg);
                }
            }
            ExprNode::Match(scrutinee, arms) => {
                if let Scrutinee::Owned(value) | Scrutinee::Outcome(value) = scrutinee {
                    self.visit(value);
                }
                for arm in arms {
                    self.visit(&arm.expr);
                }
            }
            ExprNode::Literal(value) => self.literal(value),
            ExprNode::Place(..) | ExprNode::Load(_) => {}
        }
    }
}

#[derive(Debug)]
pub(crate) struct Effects {
    pub(crate) libraries: BTreeSet<crate::ScriptLibrary>,
    pub(crate) uses_extension: bool,
    pub(crate) formats: bool,
    pub(crate) numeric: bool,
    pub(crate) closures: bool,
    pub(crate) indirect_closures: bool,
    pub(crate) continuations: bool,
    pub(crate) deferred: bool,
    pub(crate) collections: bool,
    pub(crate) rows: BTreeMap<String, BTreeSet<HostEffect>>,
    /// Closed call-graph bound before eliminating handled operations.
    pub(crate) requests: BTreeMap<String, BTreeSet<String>>,
    pub(crate) callers: BTreeMap<String, Vec<String>>,
    pub(crate) address_users: BTreeMap<String, Vec<String>>,
    pub(crate) schemes: std::sync::OnceLock<BTreeMap<String, Vec<crate::EffectScheme>>>,
}

impl Effects {
    pub(crate) fn analyze(
        functions: &BTreeMap<String, Function>,
        views: &BTreeMap<String, View>,
    ) -> Self {
        let mut uses_extension = views.values().any(|v| {
            v.input.contains_string()
                || v.output.contains_string()
                || v.locals.iter().any(|(_, t, _)| t.contains_string())
        });
        let mut callers = BTreeMap::<String, Vec<String>>::new();
        let mut collections = views.values().any(|v| {
            v.input.contains_collection()
                || v.output.contains_collection()
                || v.locals.iter().any(|(_, t, _)| t.contains_collection())
        });
        let mut numeric = views.values().any(|v| {
            v.input.contains_numeric_extension()
                || v.output.contains_numeric_extension()
                || v.locals
                    .iter()
                    .any(|(_, t, _)| t.contains_numeric_extension())
        });
        let mut formats = views.values().any(|v| {
            v.input.contains_json()
                || v.output.contains_json()
                || v.locals.iter().any(|(_, t, _)| t.contains_json())
        });
        let mut closures = false;
        let mut captures_callback_env = false;
        let mut continuations = false;
        let mut deferred = false;
        let mut libraries = BTreeSet::new();
        let mut indirect = Vec::new();
        let mut address_users = BTreeMap::<String, Vec<String>>::new();
        #[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
        enum Request<'a> {
            Host(HostEffect),
            Custom(&'a str),
        }
        let mut pending = Vec::new();
        let mut rows = BTreeMap::new();
        let mut requests = BTreeMap::<String, BTreeSet<String>>::new();
        for (name, function) in functions {
            let mut body = Body::default();
            body.visit(&function.body);
            libraries.extend(body.libraries.iter().copied());
            numeric |= body.numeric
                || function
                    .signature
                    .params
                    .iter()
                    .any(|p| p.ty.contains_numeric_extension());
            formats |= body.formats
                || function
                    .signature
                    .params
                    .iter()
                    .any(|p| p.ty.contains_json());
            collections |= body.collections
                || function
                    .signature
                    .params
                    .iter()
                    .any(|p| p.ty.contains_collection());
            closures |= body.closures;
            captures_callback_env |= body.captures_callback_env;
            deferred |= body.deferred;
            continuations |= body.continuations
                || function
                    .signature
                    .params
                    .iter()
                    .any(|p| p.ty.contains_continuation());
            uses_extension |= body.strings
                || body.closures
                || !body.io.is_empty()
                || function
                    .signature
                    .params
                    .iter()
                    .any(|p| p.ty.contains_string());
            pending.extend(
                body.io
                    .into_iter()
                    .map(|op| (name.as_str(), Request::Host(op))),
            );
            pending.extend(
                body.requests
                    .into_iter()
                    .map(|op| (name.as_str(), Request::Custom(op))),
            );
            rows.insert(name.clone(), BTreeSet::new());
            if body.indirect {
                indirect.push(name.as_str());
            }
            for target in body.pointers {
                address_users
                    .entry(target.to_owned())
                    .or_default()
                    .push(name.clone());
            }
            for target in body.calls {
                callers
                    .entry(target.to_owned())
                    .or_default()
                    .push(name.clone());
            }
        }
        // Each (function, operation) propagates once, including through cycles.
        // All indirect call sites share the closed module's address-taken set.
        let mut indirect_effects = BTreeSet::new();
        while let Some((name, op)) = pending.pop() {
            let fresh = match op {
                Request::Host(effect) => rows.get_mut(name).expect("known function").insert(effect),
                Request::Custom(key) => requests
                    .entry(name.to_owned())
                    .or_default()
                    .insert(key.to_owned()),
            };
            if !fresh {
                continue;
            }
            if address_users.contains_key(name) && indirect_effects.insert(op) {
                pending.extend(indirect.iter().map(|&parent| (parent, op)));
            }
            if let Some(parents) = callers.get(name) {
                pending.extend(parents.iter().map(|parent| (parent.as_str(), op)));
            }
        }
        Self {
            libraries,
            uses_extension: uses_extension || collections || formats || numeric || continuations,
            numeric,
            collections,
            closures,
            indirect_closures: captures_callback_env && !indirect.is_empty(),
            continuations,
            deferred,
            formats,
            rows,
            requests,
            callers,
            address_users,
            schemes: Default::default(),
        }
    }
}
