//! Preparation and invocation of ordinary Risp core modules (Kernel §§2–7).
pub mod binary;
mod byte_ops;
mod certificate;
mod control_certificate;
pub mod diagnostic_wire;
mod everyday_io;
mod library_ops;
mod process_pipeline;
mod service_codec;
mod text_regex;
pub use library_ops::{script_library, ScriptLibrary};
pub use service_codec::SQLITE_REQUEST;
pub mod numbers;
mod numeric_ops;
pub use numeric_ops::{is_numeric_op, literal as numeric_literal};
mod format_ops;
pub mod formats;

pub fn is_format_op(name: &str) -> bool {
    format_ops::signature(name).is_some()
}
mod list_ops;
pub use list_ops::ListOp;
mod record_stream;
#[cfg(test)]
mod record_stream_tests;
pub use record_stream::Format as RecordFormat;
mod script;
pub use script::{collection_read, inspects as script_inspects, is_script_primitive};
mod check;
mod datum;
mod effect_scheme;
mod effects;
mod flow;
mod host_io;
mod path_glob;
mod read;
mod restricted_host;
mod runtime;
pub use check::{binding_name, prepare, prepare_trees};
pub use effect_scheme::EffectScheme;
pub use effects::HostEffect;
pub use host_io::{ControlEvent, HostIo, ProcessHost};
pub use read::{identifier, read, read_portable, string_literal, word_literal, Node, Tree};
pub use restricted_host::RestrictedHost;

use std::collections::BTreeMap;
use std::fmt;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    ReadError,
    FrontError,
    StaticError,
    InterfaceError,
    HostError,
    Limit,
    RuntimeFault,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct SourceLocation {
    pub file: String,
    pub line: usize,
    pub column: usize,
    pub excerpt: String,
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Error {
    pub kind: Kind,
    pub offset: usize,
    pub message: String,
    pub location: Option<Box<SourceLocation>>,
}
impl Error {
    pub fn new(kind: Kind, offset: usize, message: impl Into<String>) -> Self {
        Self {
            kind,
            offset,
            message: message.into(),
            location: None,
        }
    }
}
impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.kind == Kind::Limit {
            let (reason, note) = self.message.split_once('\n').unwrap_or((&self.message, ""));
            write!(f, "{reason} at byte {}", self.offset)?;
            if !note.is_empty() {
                write!(f, "\n{note}")?;
            }
        } else {
            write!(
                f,
                "{:?} at byte {}: {}",
                self.kind, self.offset, self.message
            )?;
        }
        if let Some(location) = &self.location {
            write!(
                f,
                "\n  --> {}:{}:{}\n{}",
                location.file, location.line, location.column, location.excerpt
            )?;
        }
        Ok(())
    }
}
impl std::error::Error for Error {}
pub type Result<T> = std::result::Result<T, Error>;
fn err(kind: Kind, offset: usize, message: impl Into<String>) -> Error {
    Error::new(kind, offset, message)
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Type {
    Unit,
    Bool,
    U32,
    I64,
    F64,
    Date,
    Symbol,
    String,
    Json,
    Bytes,
    Datum,
    Outcome(Box<Type>),
    List(Box<Type>),
    Map(Box<Type>), // String keys in lexical order
    Pair(Box<Type>, Box<Type>),
    Fn(Vec<Type>, Box<Type>),
    Cont(Box<Type>, Box<Type>),
    Var(String),
}
fn host_signature(name: &str) -> Option<(Vec<Type>, Type)> {
    use Type::{Bool, List, String, Unit, U32};
    let pair = |x, y| Type::Pair(Box::new(x), Box::new(y));
    let lines = || List(Box::new(String));
    let (inputs, output) = match HostEffect::from_name(name)? {
        HostEffect::Print
        | HostEffect::Eprint
        | HostEffect::RemoveFile
        | HostEffect::MakeDir
        | HostEffect::RemoveDir => (vec![String], Unit),
        HostEffect::ReadLine => (vec![], String),
        HostEffect::NextLine => (vec![], pair(Bool, String)),
        HostEffect::ReadFile => (vec![String], String),
        HostEffect::WriteFile | HostEffect::CopyFile | HostEffect::RenamePath => {
            (vec![String, String], Unit)
        }
        HostEffect::SignalPending => (vec![], Bool),
        HostEffect::ListDir => (vec![String], lines()),
        HostEffect::Glob => (vec![String, String], lines()),
        HostEffect::EnvGet => (vec![String], pair(Bool, String)),
        HostEffect::ReadFileBytes => (vec![String], Type::Bytes),
        HostEffect::WriteFileBytes => (vec![String, Type::Bytes], Unit),
        HostEffect::ReadStdinBytes => (vec![U32], Type::Bytes),
        HostEffect::WriteStdoutBytes | HostEffect::WriteStderrBytes => (vec![Type::Bytes], Unit),
        HostEffect::RunPipeline => (
            vec![List(Box::new(lines())), String, String],
            List(Box::new(U32)),
        ),
        HostEffect::PipelineBytes => (
            vec![List(Box::new(lines())), Type::Bytes],
            pair(List(Box::new(U32)), Type::Bytes),
        ),
        HostEffect::RunProcess if name.ends_with("-transport") => {
            (vec![lines()], pair(U32, pair(String, String)))
        }
        HostEffect::RunProcess => (vec![String, lines()], pair(U32, pair(String, String))),
        HostEffect::FileInfo => (vec![String], pair(String, pair(Type::I64, Type::I64))),
        HostEffect::PathWithin => (vec![String, String], Bool),
        HostEffect::ReplaceCopy => (vec![String, String], Unit),
        HostEffect::UnixTime => (vec![], Type::I64),
        HostEffect::SleepMs => (vec![U32], Unit),
        HostEffect::AppendFile => (vec![String, String], Unit),
        HostEffect::TempFile => (vec![], String),
        HostEffect::RunProcessWith => (
            vec![String, lines(), String, Type::Map(Box::new(String)), U32],
            pair(U32, pair(String, String)),
        ),
    };
    let output = if name.starts_with("try-") {
        pair(Bool, pair(output, String))
    } else {
        output
    };
    Some((inputs, output))
}

pub fn is_host_primitive(name: &str) -> bool {
    HostEffect::from_name(name).is_some()
}

impl Type {
    pub(crate) fn takes_continuation(&self) -> bool {
        matches!(self, Self::Fn(args, _) if matches!(args.last(), Some(Self::Cont(..))))
    }

    pub fn contains_continuation(&self) -> bool {
        match self {
            Self::Cont(..) => true,
            Self::List(t) | Self::Map(t) | Self::Outcome(t) => t.contains_continuation(),
            Self::Pair(a, b) => a.contains_continuation() || b.contains_continuation(),
            Self::Fn(ps, r) => {
                ps.iter().any(Self::contains_continuation) || r.contains_continuation()
            }
            _ => false,
        }
    }
    pub fn contains_outcome(&self) -> bool {
        match self {
            Self::Outcome(_) => true,
            Self::List(t) | Self::Map(t) => t.contains_outcome(),
            Self::Pair(a, b) | Self::Cont(a, b) => a.contains_outcome() || b.contains_outcome(),
            Self::Fn(args, r) => r.contains_outcome() || args.iter().any(Self::contains_outcome),
            _ => false,
        }
    }
    pub fn contains_numeric_extension(&self) -> bool {
        match self {
            Self::I64 | Self::F64 | Self::Date => true,
            Self::List(t) | Self::Map(t) | Self::Outcome(t) => t.contains_numeric_extension(),
            Self::Pair(a, b) | Self::Cont(a, b) => {
                a.contains_numeric_extension() || b.contains_numeric_extension()
            }
            Self::Fn(ps, r) => {
                r.contains_numeric_extension() || ps.iter().any(Self::contains_numeric_extension)
            }
            _ => false,
        }
    }

    pub fn contains_json(&self) -> bool {
        match self {
            Self::Json => true,
            Self::List(x) | Self::Map(x) | Self::Outcome(x) => x.contains_json(),
            Self::Pair(a, b) | Self::Cont(a, b) => a.contains_json() || b.contains_json(),
            Self::Fn(args, r) => r.contains_json() || args.iter().any(Type::contains_json),
            _ => false,
        }
    }

    pub fn copyable(&self, bounds: &[(String, bool)]) -> bool {
        match self {
            Self::Var(n) => bounds.iter().any(|(k, b)| k == n && *b),
            Self::Datum
            | Self::Cont(..)
            | Self::String
            | Self::Json
            | Self::Bytes
            | Self::List(_)
            | Self::Map(_)
            | Self::Outcome(_) => false,
            Self::Pair(a, b) => a.copyable(bounds) && b.copyable(bounds),
            _ => true,
        }
    }
    pub fn portable(&self) -> bool {
        match self {
            Self::Var(_) | Self::Fn(..) | Self::Cont(..) => false,
            Self::List(t) | Self::Map(t) | Self::Outcome(t) => t.portable(),
            Self::Pair(a, b) => a.portable() && b.portable(),
            _ => true,
        }
    }
    pub fn ground(&self) -> bool {
        match self {
            Self::Var(_) => false,
            Self::List(t) | Self::Map(t) | Self::Outcome(t) => t.ground(),
            Self::Pair(a, b) | Self::Cont(a, b) => a.ground() && b.ground(),
            Self::Fn(args, r) => args.iter().all(Type::ground) && r.ground(),
            _ => true,
        }
    }
    pub fn substitute(&self, vars: &[(String, bool)], args: &[Self]) -> Self {
        match self {
            Self::Var(n) => vars
                .iter()
                .zip(args)
                .find(|((k, _), _)| k == n)
                .map(|(_, t)| t.clone())
                .unwrap_or_else(|| self.clone()),
            Self::Outcome(t) => Self::Outcome(Box::new(t.substitute(vars, args))),
            Self::List(t) => Self::List(Box::new(t.substitute(vars, args))),
            Self::Map(t) => Self::Map(Box::new(t.substitute(vars, args))),
            Self::Pair(a, b) => Self::Pair(
                Box::new(a.substitute(vars, args)),
                Box::new(b.substitute(vars, args)),
            ),
            Self::Cont(a, r) => Self::Cont(
                Box::new(a.substitute(vars, args)),
                Box::new(r.substitute(vars, args)),
            ),
            Self::Fn(ps, r) => Self::Fn(
                ps.iter().map(|t| t.substitute(vars, args)).collect(),
                Box::new(r.substitute(vars, args)),
            ),
            t => t.clone(),
        }
    }
}
pub enum Datum {
    Nil,
    Bool(bool),
    Num(u32),
    Sym(String),
    Cons(Box<Datum>, Box<Datum>),
}
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Value {
    Unit,
    Bool(bool),
    U32(u32),
    I64(i64),
    F64(numbers::Float),
    Date(numbers::Date),
    Symbol(String),
    String(String),
    Json(formats::Json),
    Bytes(Vec<u8>),
    Datum(Datum),
    Success(Box<Value>),
    Failure(String),
    List(Vec<Value>),
    Map(BTreeMap<String, Value>),
    Pair(Box<Value>, Box<Value>),
    #[doc(hidden)]
    Function(String),
    #[doc(hidden)]
    Closure(String, std::sync::Arc<[Value]>),
    #[doc(hidden)]
    Continuation(u64, String, Vec<Value>),
    #[doc(hidden)]
    Moved,
}
pub type Id = usize;
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Owned,
    Mut,
    Shared,
}
#[derive(Clone, Debug)]
pub struct Param {
    pub id: Id,
    pub name: String,
    pub ty: Type,
    pub mode: Mode,
}
#[derive(Clone, Debug)]
pub struct Signature {
    pub generics: Vec<(String, bool)>,
    pub params: Vec<Param>,
    pub result: Type,
}
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct Place {
    pub root: Id,
    pub fields: Vec<usize>,
}
#[derive(Clone, Debug)]
pub struct Expr {
    pub statement_offsets: Vec<usize>,
    pub offset: usize,
    pub ty: Type,
    pub node: ExprNode,
}
#[derive(Clone, Debug)]
pub enum ExprNode {
    Literal(Value),
    Place(Place, bool), // true = statically Copy
    Primitive(String, Vec<Expr>),
    If(Box<Expr>, Box<Expr>, Box<Expr>),
    ForEach(Id, Box<Expr>, Box<Expr>),
    Block(Vec<Stmt>, Box<Expr>),
    Load(Id),
    Call(String, Vec<Type>, Vec<Actual>),
    Function(String, Vec<Type>),
    /// Lifted target followed by the lexical values saved at creation.
    Closure(String, Vec<Expr>),
    Invoke(Box<Expr>, Vec<Expr>),
    Match(Scrutinee, Vec<Arm>),
}
#[derive(Clone, Debug)]
pub enum Scrutinee {
    Outcome(Box<Expr>),
    Owned(Box<Expr>),
    Shared(Id),
}
#[derive(Clone, Debug)]
pub struct Arm {
    pub binders: Vec<Id>,
    pub expr: Expr,
}
#[derive(Clone, Debug)]
pub enum Actual {
    Owned(Expr),
    Share(Place),
    Reborrow(Id),
}
#[derive(Clone, Debug)]
pub enum Stmt {
    BindOk(Id, Expr),
    Bind(Id, bool, Type, Expr),
    Borrow {
        id: Id,
        unique: bool,
        input: Place,
        projection: Vec<usize>,
        via: Option<String>,
    },
    Assign(Place, Expr),
    Replace(Place, Expr),
    Write(Id, Expr),
    Touch(Id),
    Drop(Expr),
}
#[derive(Clone, Debug)]
pub struct Function {
    pub signature: Signature,
    pub body: Expr,
    // Keep the actual input to the static flow checks for independent verification.
    flow: Vec<flow::Flow>,
    loans: flow::Loans,
}
#[derive(Clone, Debug)]
pub struct View {
    pub unique: bool,
    pub input: Type,
    pub output: Type,
    pub path: Vec<usize>,
    pub locals: Vec<(bool, Type, Expr)>,
}
#[derive(Debug)]
pub struct Ready {
    functions: BTreeMap<String, Function>,
    views: BTreeMap<String, View>,
    public: Vec<String>,
    operations: BTreeMap<String, (Vec<Type>, Type)>,
    effects: effects::Effects,
}
impl Ready {
    /// Monomorphic signatures keyed by qualified, module-resolved operation.
    pub fn effect_operations(&self) -> &BTreeMap<String, (Vec<Type>, Type)> {
        &self.operations
    }

    /// An open definition may be called under a handler, but never directly
    /// from the host. Refuse before evaluating even the first operand.
    pub fn check_entry_effects(&self, name: &str) -> Result<()> {
        if self.operations.is_empty() {
            return Ok(());
        }
        let row = self
            .effect_scheme(name)
            .ok_or_else(|| err(Kind::InterfaceError, 0, "unknown entry"))?;
        if !row.custom.is_empty() {
            let open = row.custom.iter().cloned().collect::<Vec<_>>().join(", ");
            return Err(err(
                Kind::StaticError,
                self.functions[name].body.offset,
                format!("unhandled effect in {name}: {open}"),
            ));
        }
        Ok(())
    }

    /// Whether execution may reach a host primitive. Indirect calls
    /// conservatively include every function whose address the module takes.
    pub fn may_perform_io(&self, name: &str) -> bool {
        self.host_effects(name).is_some_and(|row| !row.is_empty())
    }
    /// Whether a successful validated CLI call leaves its Unit return unprinted.
    pub fn suppresses_unit_return(&self, name: &str, types: &[Type]) -> bool {
        self.may_perform_io(name)
            && self.functions.get(name).is_some_and(|f| {
                let sig = &f.signature;
                sig.result.substitute(&sig.generics, types) == Type::Unit
            })
    }
    /// The conservative operation set for a resolved function in this module.
    pub fn host_effects(&self, name: &str) -> Option<&std::collections::BTreeSet<HostEffect>> {
        self.effects.rows.get(name)
    }
    /// Infer the effects of this invocation as a function of its callback arguments.
    pub fn effect_scheme(&self, name: &str) -> Option<&EffectScheme> {
        self.effect_scheme_at(name, 0)
    }
    /// Stage zero is the invocation itself. Stage k+1 bounds calling a function
    /// in the value returned by stage k. The declared result type bounds k.
    pub fn effect_scheme_at(&self, name: &str, stage: usize) -> Option<&EffectScheme> {
        self.effects
            .schemes
            .get_or_init(|| effect_scheme::infer(self))
            .get(name)?
            .get(stage)
    }
    /// Whether execution needs the numeric and calendar primitives or types.
    pub fn uses_numeric_extension(&self) -> bool {
        self.effects.numeric
    }
    pub fn uses_script_library(&self, library: ScriptLibrary) -> bool {
        self.effects.libraries.contains(&library)
    }
    pub fn uses_formats(&self) -> bool {
        self.effects.formats
    }

    pub fn uses_collections(&self) -> bool {
        self.effects.collections
    }

    /// Whether function values in this module need an environment.
    pub fn uses_closures(&self) -> bool {
        self.effects.closures
    }

    /// Whether the module uses linear continuations and needs fresh dynamic IDs.
    pub fn uses_continuations(&self) -> bool {
        self.effects.continuations
    }
    /// Whether any handler has a suffix to run on a completed answer.
    pub fn uses_deferred_resumption(&self) -> bool {
        self.effects.deferred
    }

    /// Whether this module uses features outside the core typing certificate.
    pub fn uses_host_extension(&self) -> bool {
        self.effects.uses_extension
    }
    pub fn functions(&self) -> &BTreeMap<String, Function> {
        &self.functions
    }
    pub fn views(&self) -> &BTreeMap<String, View> {
        &self.views
    }
    pub fn public_names(&self) -> &[String] {
        &self.public
    }
}

/// A source access or a single cleanup visit observed on a checked call.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TraceEvent {
    pub activation: usize,
    pub function: String,
    pub offset: usize,
    pub root: usize,
    pub fields: Vec<usize>,
    pub children: Vec<usize>,
    pub operation: &'static str,
    pub referent_tag: &'static str,
    /// Detached subtree visited during cleanup of a replacement.
    pub retired_tag: Option<&'static str>,
}
