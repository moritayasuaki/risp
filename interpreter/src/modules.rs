//! File-relative imports for the ordinary language. Link before checking so
//! type, ownership, effect and execution paths all see the same declarations.
use crate::{analyze, prepare, Error, Kind, Ready, Result};
use risp_kernel::{binding_name, read, Node, Tree};
use std::collections::{BTreeMap, BTreeSet};
use std::fs;
use std::path::{Path, PathBuf};

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum SourceId {
    File(PathBuf),
    Standard(&'static str),
    Cmtt(String),
    Package(String, String),
    Stdin,
}

#[derive(Clone, Copy)]
enum Imports {
    All,
    EmbeddedOnly,
}

impl SourceId {
    fn label(&self) -> String {
        match self {
            Self::File(path) => path.display().to_string(),
            Self::Standard(name) => (*name).into(),
            Self::Cmtt(path) => path.clone(),
            Self::Stdin => "<stdin>".into(),
            Self::Package(n, p) => format!("pkg/{n}/{p}"),
        }
    }

    fn resolve(
        &self,
        name: &str,
        project_base: &Path,
        packages: &mut crate::packages::Resolver,
        imports: Imports,
    ) -> std::result::Result<Self, String> {
        match name {
            "std/cli" => return Ok(Self::Standard("std/cli")),
            "std/http" => return Ok(Self::Standard("std/http")),
            "std/sqlite" => return Ok(Self::Standard("std/sqlite")),
            "std/json" => return Ok(Self::Standard("std/json")),
            "std/csv" => return Ok(Self::Standard("std/csv")),
            "std/date" => return Ok(Self::Standard("std/date")),
            "std/os" => return Ok(Self::Standard("std/os")),
            "std/core" => return Ok(Self::Standard("std/core")),
            "std/test" => return Ok(Self::Standard("std/test")),
            _ if name.starts_with("std/") => return Err(format!("unknown standard module {name}")),
            _ => {}
        }
        // Only the private bridge has this identity. No guest import can
        // select it, even with a path identical to an embedded module.
        if let Self::Cmtt(owner) = self {
            return crate::packages::relative_module(owner, name).map(Self::Cmtt);
        }
        if matches!(imports, Imports::EmbeddedOnly) {
            return Err("restricted source may import only embedded std/ modules".into());
        }
        if let Some(import) = name.strip_prefix("pkg/") {
            let package = (|| {
                let (package, path) = crate::packages::split_import(import)?;
                let owner = match self {
                    Self::Package(n, _) => Some(n.as_str()),
                    _ => None,
                };
                packages.require(project_base, owner, &package)?;
                Ok(Self::Package(package, path))
            })();
            if package.is_ok() {
                return package;
            }
            // A pre-package program may already have an ordinary directory
            // called "pkg". Preserve that import when it names an existing file.
            let legacy = match self {
                Self::Package(n, p) => crate::packages::relative_module(p, name)
                    .ok()
                    .filter(|path| packages.has_module(n, path))
                    .map(|path| Self::Package(n.clone(), path)),
                Self::File(p) => fs::canonicalize(p.parent().unwrap_or(Path::new(".")).join(name))
                    .ok()
                    .filter(|p| p.is_file())
                    .map(Self::File),
                Self::Stdin => fs::canonicalize(name)
                    .ok()
                    .filter(|p| p.is_file())
                    .map(Self::File),
                Self::Standard(_) | Self::Cmtt(_) => None,
            };
            return legacy.map(Ok).unwrap_or(package);
        }
        let base = match self {
            Self::File(p) => p.parent().unwrap_or(Path::new(".")),
            Self::Stdin => Path::new("."),
            Self::Standard(_) => return Err("standard modules import by their std/ name".into()),
            Self::Cmtt(_) => unreachable!("embedded imports resolve before file lookup"),
            Self::Package(n, p) => {
                return Ok(Self::Package(
                    n.clone(),
                    crate::packages::relative_module(p, name)?,
                ))
            }
        };
        let path = base.join(name);
        fs::canonicalize(&path)
            .map(Self::File)
            .map_err(|e| format!("{}: {e}", path.display()))
    }

    fn read(&self, packages: &crate::packages::Resolver) -> Result<String> {
        match self {
            Self::Cmtt(path) => cmtt_source(path),
            Self::File(path) => {
                let bytes =
                    fs::read(path).map_err(|e| front(0, format!("{}: {e}", path.display())))?;
                decode(bytes, &self.label())
            }
            Self::Package(n, p) => packages.source(n, p).map_err(|e| front(0, e)),
            Self::Standard("std/cli") => Ok(include_str!("../../stdlib/cli.risp").into()),
            Self::Standard("std/http") => Ok(include_str!("../../stdlib/http.risp").into()),
            Self::Standard("std/sqlite") => Ok(include_str!("../../stdlib/sqlite.risp").into()),
            Self::Standard("std/json") => Ok(include_str!("../../stdlib/json.risp").into()),
            Self::Standard("std/csv") => Ok(include_str!("../../stdlib/csv.risp").into()),
            Self::Standard("std/date") => Ok(include_str!("../../stdlib/date.risp").into()),
            Self::Standard("std/os") => Ok(include_str!("../../stdlib/os.risp").into()),
            Self::Standard("std/core") => Ok(include_str!("../../stdlib/core.risp").into()),
            Self::Standard("std/test") => Ok(include_str!("../../stdlib/test.risp").into()),
            _ => unreachable!("resolved standard module or file"),
        }
    }
}

// The staging engine uses the ordinary linker over a closed set of
// sources. Paths are relative to the checkout, never the current directory.
fn cmtt_source(path: &str) -> Result<String> {
    macro_rules! embedded {
        ($($file:literal),+ $(,)?) => {
            match path {
                $($file => Ok(include_str!(concat!("../../", $file)).into()),)+
                _ => Err(front(0, format!("unknown embedded CMTT module {path}"))),
            }
        };
    }
    embedded!(
        "interpreter/cmtt/bridge.risp",
        "interpreter/cmtt/trace.risp",
        "bootstrap/reader.risp",
        "stdlib/cmtt/annotate.risp",
        "stdlib/cmtt/binary.risp",
        "stdlib/cmtt/compact-spans.risp",
        "stdlib/cmtt/context.risp",
        "stdlib/cmtt/diagnostics.risp",
        "stdlib/cmtt/direct.risp",
        "stdlib/cmtt/executable.risp",
        "stdlib/cmtt/locations.risp",
        "stdlib/cmtt/names.risp",
        "stdlib/cmtt/origins.risp",
        "stdlib/cmtt/phase-check.risp",
        "stdlib/cmtt/phase-core.risp",
        "stdlib/cmtt/phase-eval.risp",
        "stdlib/cmtt/phases.risp",
        "stdlib/cmtt/polymorphic.risp",
        "stdlib/cmtt/reader.risp",
        "stdlib/cmtt/syntax.risp",
    )
}

/// Return ordinary linked source for the kernel. Calling interpreter
/// preparation here would recursively enter the staging engine.
pub(crate) fn embedded_cmtt() -> Result<String> {
    let id = SourceId::Cmtt("interpreter/cmtt/bridge.risp".into());
    let source = id.read(&Default::default())?;
    Ok(load(id, source, Imports::EmbeddedOnly)?.text)
}

fn front(offset: usize, msg: impl Into<String>) -> Error {
    Error::new(Kind::FrontError, offset, msg)
}

fn decode(bytes: Vec<u8>, label: &str) -> Result<String> {
    String::from_utf8(bytes).map_err(|bad| {
        let error = Error::new(
            Kind::ReadError,
            bad.utf8_error().valid_up_to(),
            "source must be valid UTF-8",
        );
        crate::diagnostic::annotate(error, label, &String::from_utf8_lossy(bad.as_bytes()))
    })
}

struct Import {
    from: SourceId,
    // Empty selects every exported definition.
    names: Vec<(String, String)>,
    at: usize,
}

struct Module {
    id: SourceId,
    text: String,
    forms: Vec<Tree>,
    imports: Vec<Import>,
    names: BTreeSet<String>,
    exports: BTreeSet<String>,
}

impl Module {
    fn parse(
        id: SourceId,
        text: String,
        forms: Vec<Tree>,
        base: &Path,
        packages: &mut crate::packages::Resolver,
        imports: Imports,
    ) -> Result<Self> {
        let mut module = Self {
            id,
            text,
            forms,
            imports: Vec::new(),
            names: BTreeSet::new(),
            exports: BTreeSet::new(),
        };
        module
            .read_declarations(base, packages, imports)
            .map_err(|e| at_module(e, &module))?;
        Ok(module)
    }

    fn read_declarations(
        &mut self,
        base: &Path,
        packages: &mut crate::packages::Resolver,
        imports: Imports,
    ) -> Result<()> {
        let mut exports = None;
        for t in &self.forms {
            match t.form()? {
                ("def" | "view" | "effect", [name, ..]) => {
                    let name = binding_name(name)?;
                    if !self.names.insert(name.clone()) {
                        return Err(front(t.start, format!("duplicate definition {name}")));
                    }
                }
                ("import", [path, rest @ ..]) => {
                    let Node::String(path) = &path.node else {
                        return Err(front(t.start, "expected quoted import path"));
                    };
                    let from = self
                        .id
                        .resolve(path, base, packages, imports)
                        .map_err(|e| front(t.start, e))?;
                    let mut selected = Vec::new();
                    for n in rest {
                        if let Node::List(xs) = &n.node {
                            let [item, keyword, alias] = xs.as_slice() else {
                                return Err(front(n.start, "expected (name as alias)"));
                            };
                            if keyword.atom()? != "as" {
                                return Err(front(keyword.start, "expected as"));
                            }
                            selected.push((binding_name(item)?, binding_name(alias)?));
                        } else {
                            let name = binding_name(n)?;
                            selected.push((name.clone(), name));
                        }
                    }
                    self.imports.push(Import {
                        from,
                        names: selected,
                        at: t.start,
                    });
                }
                ("export", items) => {
                    let declared = exports.get_or_insert_with(BTreeMap::new);
                    for item in items {
                        let name = binding_name(item)?;
                        if declared.insert(name.clone(), item.start).is_some() {
                            return Err(front(item.start, format!("duplicate export {name}")));
                        }
                    }
                }
                _ => {
                    return Err(front(
                        t.start,
                        "a linked module contains def, view, effect, import and export forms",
                    ))
                }
            }
        }
        self.exports = match exports {
            Some(names) => {
                for (name, &offset) in &names {
                    if !self.names.contains(name) {
                        return Err(front(offset, format!("undefined export {name}")));
                    }
                }
                names.into_keys().collect()
            }
            None => self.names.clone(),
        };
        Ok(())
    }
}

type Scope = BTreeMap<String, String>;
type Edits = Vec<(usize, usize, String)>;

fn reference(
    t: &Tree,
    scope: Option<&Scope>,
    root_names: &BTreeSet<String>,
    edits: &mut Edits,
) -> Result<()> {
    let key = t.atom()?;
    match scope.and_then(|names| names.get(key)) {
        Some(mapped) if mapped != key => edits.push((t.start, t.end, mapped.clone())),
        None if root_names.contains(key) => {
            let message = if scope.is_some() {
                format!("{key} is outside this module's imports")
            } else {
                format!("{key} is private to the generated module")
            };
            return Err(front(t.start, message));
        }
        _ => {}
    }
    Ok(())
}

// Effect families participate in ordinary imports and aliases. Only the
// prefix is a module name. The operation and clause binders stay local.
fn operation_reference(t: &Tree, scope: Option<&Scope>, edits: &mut Edits) -> Result<()> {
    // The kernel resolves operation names in unlinked interaction probes.
    let Some(scope) = scope else { return Ok(()) };
    let (family, _) = t
        .atom()?
        .split_once('.')
        .ok_or_else(|| front(t.start, "expected Effect.operation"))?;
    let linked = scope
        .get(family)
        .ok_or_else(|| front(t.start, format!("unknown or unimported effect {family}")))?;
    if linked != family {
        edits.push((t.start, t.start + family.len(), linked.clone()));
    }
    Ok(())
}

/// Apply module privacy to a REPL operand without rewriting it. The
/// regular kernel checks all other names against the session declarations.
pub(crate) fn check_interaction(t: &Tree, private: &BTreeSet<String>) -> Result<()> {
    expression(t, None, private, &mut Edits::new())
}

// Only global reference positions are rewritten. A local binder, quoted data
// or a same-spelled type parameter has independent lexical meaning.
fn expression(
    t: &Tree,
    scope: Option<&Scope>,
    root: &BTreeSet<String>,
    edits: &mut Edits,
) -> Result<()> {
    let Node::List(parts) = &t.node else {
        return Ok(());
    };
    let Some((head, args)) = parts.split_first() else {
        return Ok(());
    };
    let walk = |xs: &[Tree], edits: &mut Edits| -> Result<()> {
        for x in xs {
            expression(x, scope, root, edits)?;
        }
        Ok(())
    };
    let Ok(op) = head.atom() else {
        expression(head, scope, root, edits)?;
        return walk(args, edits);
    };
    match (op, args) {
        ("quote" | "symbol", _) => Ok(()),
        ("inst" | "fn-val" | "via", [n, ..]) => reference(n, scope, root, edits),
        ("lambda" | "cont", [_, _, body]) => expression(body, scope, root, edits),
        ("resume", [_, arg]) => expression(arg, scope, root, edits),
        ("perform", [key, values @ ..]) => {
            operation_reference(key, scope, edits)?;
            walk(values, edits)
        }
        ("handle", [body, clauses @ ..]) => {
            expression(body, scope, root, edits)?;
            for clause in clauses {
                let [key, _, rhs] = clause.list()? else {
                    return Err(front(clause.start, "malformed handler clause"));
                };
                operation_reference(key, scope, edits)?;
                expression(rhs, scope, root, edits)?;
            }
            Ok(())
        }
        ("ok" | "err", _) if scope.is_some_and(|names| !names.contains_key(op)) => {
            // Resolve these short constructor names in their own module.
            // A different module may define an ordinary function named ok or err.
            edits.push((head.start, head.end, format!("result-{op}")));
            if op == "err" && args.len() == 2 {
                expression(&args[1], scope, root, edits)
            } else {
                walk(args, edits)
            }
        }
        ("result-err", [_, v]) => expression(v, scope, root, edits),
        ("let" | "let-mut" | "let-ok", [_, value]) => expression(value, scope, root, edits),
        ("let" | "let-mut", [_, _, rest @ ..]) => walk(rest, edits),
        ("for-each" | "list", [_, rest @ ..]) => walk(rest, edits),
        ("map-empty", _) => Ok(()),
        ("match-datum" | "match-ref" | "match-result", [subject, arms @ ..]) => {
            expression(subject, scope, root, edits)?;
            for arm in arms {
                if let Some(body) = arm.list()?.last() {
                    expression(body, scope, root, edits)?;
                }
            }
            Ok(())
        }
        _ => {
            reference(head, scope, root, edits)?;
            walk(args, edits)
        }
    }
}

pub(crate) fn mask_shebang(mut text: String) -> String {
    if text.starts_with("#!") {
        let end = text.find('\n').unwrap_or(text.len());
        text.replace_range(..end, &" ".repeat(end));
    }
    text
}

enum SourceMap {
    Single(String),
    Linked {
        files: Vec<(String, String)>,
        // (offset in linked source, corresponding local offset, index in files)
        marks: Vec<(usize, usize, usize)>,
    },
}

/// Expanded ordinary source, with a public interface belonging to the entry file.
pub struct LoadedSource {
    text: String,
    exports: Option<BTreeSet<String>>,
    map: SourceMap,
}

impl LoadedSource {
    pub fn source(&self) -> &str {
        &self.text
    }
    /// Translate a linked source offset back to the file containing the expression.
    pub(crate) fn origin_at(&self, offset: usize) -> (&str, &str, usize) {
        match &self.map {
            SourceMap::Single(label) => (label, &self.text, offset.min(self.text.len())),
            SourceMap::Linked { files, marks } => {
                let i = marks.partition_point(|mark| mark.0 <= offset) - 1;
                let (global, local, file) = marks[i];
                let (label, text) = &files[file];
                // Rewritten names can be longer than the original token, and each
                // linked file ends with an artificial newline.
                let end = marks
                    .get(i + 1)
                    .filter(|m| m.2 == file)
                    .map_or(text.len(), |m| m.1);
                (label, text, local.saturating_add(offset - global).min(end))
            }
        }
    }
    pub fn locate(&self, mut error: Error) -> Error {
        let (label, text, offset) = self.origin_at(error.offset);
        error.offset = offset;
        crate::diagnostic::annotate(error, label, text)
    }
    pub fn analyze(&self) -> Result<Vec<String>> {
        let mut names = analyze(&self.text).map_err(|e| self.locate(e))?;
        if let Some(exports) = &self.exports {
            names.retain(|n| exports.contains(n));
        }
        Ok(names)
    }
    pub fn prepare(&self) -> Result<Ready> {
        let mut ready = prepare(&self.text).map_err(|e| self.locate(e))?;
        if let Some(exports) = &self.exports {
            ready.public.retain(|n| exports.contains(n));
        }
        Ok(ready)
    }
}

fn at_module(error: Error, module: &Module) -> Error {
    crate::diagnostic::annotate(error, &module.id.label(), &module.text)
}

fn load(id: SourceId, input: String, imports: Imports) -> Result<LoadedSource> {
    let text = mask_shebang(input);
    let forms = read(&text).map_err(|e| crate::diagnostic::annotate(e, &id.label(), &text))?;
    if !forms
        .iter()
        .any(|t| matches!(t.form(), Ok(("import" | "export", _))))
    {
        return Ok(LoadedSource {
            text,
            exports: None,
            map: SourceMap::Single(id.label()),
        });
    }
    let base = match &id {
        SourceId::File(p) => p.parent().unwrap_or(Path::new(".")).to_owned(),
        _ => PathBuf::from("."),
    };
    let mut packages = crate::packages::Resolver::default();
    let entry = Module::parse(id.clone(), text, forms, &base, &mut packages, imports)?;
    let root_names = entry.names.clone();
    let public = entry.exports.clone();
    let mut modules = Vec::new();
    let mut done = BTreeMap::new();
    let mut visiting = BTreeSet::from([id]);
    let mut stack = vec![(entry, 0)];
    while let Some((module, next)) = stack.last_mut() {
        if let Some(import) = module.imports.get(*next) {
            *next += 1;
            let child = &import.from;
            if done.contains_key(child) {
                continue;
            }
            if !visiting.insert(child.clone()) {
                let mut labels = stack.iter().map(|(m, _)| m.id.label()).collect::<Vec<_>>();
                // The last import is the edge closing the cycle.
                let (last, n) = stack.last().expect("importing module");
                labels.push(last.imports[n - 1].from.label());
                return Err(at_module(
                    front(
                        last.imports[n - 1].at,
                        format!("import cycle: {}", labels.join(" -> ")),
                    ),
                    last,
                ));
            }
            let text = mask_shebang(child.read(&packages).map_err(|error| {
                if error.kind == Kind::ReadError {
                    error
                } else {
                    at_module(front(import.at, error.message), module)
                }
            })?);
            let label = child.label();
            let locate = |e| crate::diagnostic::annotate(e, &label, &text);
            let forms = read(&text).map_err(locate)?;
            let dependency =
                Module::parse(child.clone(), text, forms, &base, &mut packages, imports)?;
            stack.push((dependency, 0));
        } else {
            let (module, _) = stack.pop().expect("finished module");
            visiting.remove(&module.id);
            done.insert(module.id.clone(), modules.len());
            modules.push(module);
        }
    }
    let mut prefix = "__risp_module_".to_string();
    while modules.iter().any(|m| m.text.contains(&prefix)) {
        prefix.push('_');
    }
    let mut output = String::new();
    let mut marks = Vec::new();
    for (i, m) in modules.iter().enumerate() {
        let is_entry = i + 1 == modules.len();
        let symbol = |index: usize, n: &str| format!("{prefix}{index}_{n}");
        let mut scope: Scope = m
            .names
            .iter()
            .map(|n| (n.clone(), if is_entry { n.clone() } else { symbol(i, n) }))
            .collect();
        for imp in &m.imports {
            let j = done[&imp.from];
            let target = &modules[j];
            let selected: Vec<_> = if imp.names.is_empty() {
                target.exports.iter().map(|s| (s, s)).collect()
            } else {
                imp.names.iter().map(|(n, a)| (n, a)).collect()
            };
            for (name, alias) in selected {
                if !target.exports.contains(name) {
                    return Err(at_module(
                        front(
                            imp.at,
                            format!("{} does not export {name}", target.id.label()),
                        ),
                        m,
                    ));
                }
                let linked = symbol(j, name);
                if let Some(existing) = scope.insert(alias.clone(), linked.clone()) {
                    if linked != existing {
                        return Err(at_module(
                            front(imp.at, format!("ambiguous import {alias}; choose an alias")),
                            m,
                        ));
                    }
                }
            }
        }
        let mut edits = Vec::new();
        for form in &m.forms {
            match form.form().map_err(|e| at_module(e, m))? {
                ("effect", [n, ..]) => {
                    reference(n, Some(&scope), &root_names, &mut edits)
                        .map_err(|e| at_module(e, m))?;
                }
                ("def" | "view", [n, _, _, _, body]) => {
                    reference(n, Some(&scope), &root_names, &mut edits)
                        .map_err(|e| at_module(e, m))?;
                    expression(body, Some(&scope), &root_names, &mut edits)
                        .map_err(|e| at_module(e, m))?;
                }
                ("import" | "export", _) => {
                    let blank = m.text.as_bytes()[form.start..form.end]
                        .iter()
                        .map(|&b| if b == b'\n' { '\n' } else { ' ' })
                        .collect();
                    edits.push((form.start, form.end, blank));
                }
                _ => {
                    return Err(at_module(
                        front(form.start, "malformed module declaration"),
                        m,
                    ))
                }
            }
        }
        edits.sort_by_key(|e| e.0);
        let mut cursor = 0;
        marks.push((output.len(), 0, i));
        for (start, end, replacement) in edits {
            output.push_str(&m.text[cursor..start]);
            marks.push((output.len(), start, i));
            output.push_str(&replacement);
            marks.push((output.len(), end, i));
            cursor = end;
        }
        output.push_str(&m.text[cursor..]);
        output.push('\n');
    }
    Ok(LoadedSource {
        text: output,
        exports: Some(public),
        map: SourceMap::Linked {
            files: modules
                .into_iter()
                .map(|m| (m.id.label(), m.text))
                .collect(),
            marks,
        },
    })
}

/// Read a source file and its imports. All paths resolve from the importing file.
pub fn load_file(path: &Path) -> Result<LoadedSource> {
    load_entry(path, Imports::All)
}

/// Load the program normally, then read a separate proof-only file without linking
/// it into the program or giving its declarations access to program-local LF rules.
pub fn prove_file(program: &Path, contract: &Path) -> Result<Vec<String>> {
    let ready = load_file(program)?.prepare()?;
    let id = SourceId::File(contract.to_owned());
    let text = id.read(&Default::default())?;
    ready
        .prove_contract(&text)
        .map_err(|e| crate::diagnostic::annotate(e, &id.label(), &text))
}

/// Loading source happens before runtime grants exist. Restricted scripts can
/// link embedded standard modules without opening any guest-selected paths.
pub fn load_restricted_file(path: &Path) -> Result<LoadedSource> {
    load_entry(path, Imports::EmbeddedOnly)
}

fn load_entry(path: &Path, imports: Imports) -> Result<LoadedSource> {
    let path = fs::canonicalize(path).map_err(|e| front(0, format!("{}: {e}", path.display())))?;
    let id = SourceId::File(path);
    let input = id.read(&Default::default())?;
    load(id, input, imports)
}

/// Check an unsaved buffer using its document's path for imports and diagnostics.
pub(crate) fn load_buffer(path: &Path, input: String) -> Result<LoadedSource> {
    // A new document might not have been saved to disk yet.
    let path = fs::canonicalize(path).unwrap_or_else(|_| path.to_path_buf());
    load(SourceId::File(path), input, Imports::All)
}

/// The path is a diagnostic label only. Never consult the document, a package
/// manifest or another file while checking restricted, in-memory source.
pub(crate) fn load_restricted_buffer(path: &Path, input: String) -> Result<LoadedSource> {
    load(
        SourceId::File(path.to_owned()),
        input,
        Imports::EmbeddedOnly,
    )
}

/// Resolve a script read from stdin, interpreting relative paths from the working directory.
pub fn load_stdin(input: String) -> Result<LoadedSource> {
    load(SourceId::Stdin, input, Imports::All)
}

pub fn load_stdin_bytes(bytes: Vec<u8>) -> Result<LoadedSource> {
    load_stdin(decode(bytes, "<stdin>")?)
}

/// Read declared edges even if typechecking fails. Never open a project file
/// to discover dependencies while someone is typing an import.
pub(crate) fn editor_dependencies(source: &str) -> Result<String> {
    let mut packages = crate::packages::Resolver::default();
    let mut todo = vec![(SourceId::Stdin, read(source)?)];
    let mut seen = BTreeSet::new();
    let mut lines = Vec::new();
    while let Some((id, forms)) = todo.pop() {
        for form in forms {
            let Ok(("import", [path, names @ ..])) = form.form() else {
                continue;
            };
            let Node::String(name) = &path.node else {
                continue;
            };
            let owner = if id == SourceId::Stdin {
                "Draft".to_owned()
            } else {
                id.label()
            };
            let status =
                match id.resolve(name, Path::new("."), &mut packages, Imports::EmbeddedOnly) {
                    Ok(child @ SourceId::Standard(_)) => {
                        if seen.insert(child.clone()) {
                            let text = child.read(&packages)?;
                            todo.push((child, read(&text)?));
                        }
                        "embedded"
                    }
                    _ if name.starts_with("std/") => "unknown",
                    _ => "blocked",
                };
            let selected = if names.is_empty() {
                "all exports".to_string()
            } else {
                names
                    .iter()
                    .map(crate::tree::show)
                    .collect::<Vec<_>>()
                    .join(", ")
            };
            lines.push(format!(
                "  {owner} → {} · {status}\n    {selected}",
                crate::tree::show(path)
            ));
        }
    }
    Ok(if lines.is_empty() {
        "Modules  none".to_owned()
    } else {
        format!("Modules\n{}", lines.join("\n"))
    })
}

/// Return the original source of an exported standard-library declaration.
/// Restrict lookup at resolution time, before reading or parsing the module.
pub(crate) fn editor_export(path: &Tree, name: &str) -> Option<String> {
    let Node::String(path) = &path.node else {
        return None;
    };
    let mut packages = crate::packages::Resolver::default();
    let base = Path::new(".");
    let imports = Imports::EmbeddedOnly;
    let id @ SourceId::Standard(_) = SourceId::Stdin
        .resolve(path, base, &mut packages, imports)
        .ok()?
    else {
        return None;
    };
    let text = id.read(&packages).ok()?;
    let forms = read(&text).ok()?;
    let module = Module::parse(id, text, forms, base, &mut packages, imports).ok()?;
    if !module.exports.contains(name) {
        return None;
    }
    let form = module.forms.iter().find(
        |t| matches!(t.form(), Ok(("def"|"view"|"effect",[n,..])) if n.atom().ok()==Some(name)),
    )?;
    Some(module.text[form.start..form.end].to_string())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bridge_identity_cannot_be_selected_by_a_restricted_document() {
        let guest = load_restricted_buffer(
            Path::new("interpreter/cmtt/bridge.risp"),
            r#"(import "../../stdlib/cmtt/syntax.risp" atom)"#.into(),
        );
        assert!(matches!(guest, Err(e) if e.message.contains("may import only embedded")));
        risp_kernel::prepare(&embedded_cmtt().unwrap()).unwrap();
    }

    #[test]
    fn generated_helpers_are_private_only_in_reference_positions() {
        let private = BTreeSet::from(["hidden".to_string()]);
        for form in read("(hidden 0) (fn-val hidden) ((inst hidden U32) 1)").unwrap() {
            assert!(check_interaction(&form, &private).is_err());
        }
        for form in read("(quote (hidden 0)) (lambda ((hidden U32)) U32 hidden)").unwrap() {
            check_interaction(&form, &private).unwrap();
        }
    }
}
