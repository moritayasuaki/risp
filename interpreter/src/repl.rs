//! Evaluate interactive forms with the same linker, type checker and host as scripts.
mod console;
#[cfg(target_os = "macos")]
pub mod isolation;
#[cfg(target_os = "linux")]
#[path = "repl/linux.rs"]
pub mod isolation;
pub mod limits;
pub mod review;
pub mod symbols;
pub mod views;
use crate::{host, modules, HostIo, ProcessHost, Ready, Type, Value};
use risp_kernel::{binding_name, read, ExprNode, Stmt, Tree};
use std::collections::{BTreeMap, BTreeSet};
use std::error::Error;
use std::io::{self, IsTerminal, Write};
use std::path::{Path, PathBuf};

type Result<T> = std::result::Result<T, Box<dyn Error>>;
const HELP: &str = "Enter an expression, a def, a view, an import, or (let name [Type] expression).
A staged or contextual module installs its checked functions in the session.
:type EXPR      show the inferred result type
:effects EXPR   show the effects of evaluating EXPR
:reset          forget definitions, imports and bindings
:help           show these commands
:quit           leave the REPL";

#[derive(Clone, Copy)]
enum Access {
    Console,
    Trusted,
}

impl Access {
    // Apply the same import boundary to the document, every interactive
    // declaration and each synthetic type/effect probe.
    fn prepare(self, path: Option<&Path>, text: String) -> Result<Ready> {
        let module = match self {
            Self::Console => {
                modules::load_restricted_buffer(path.unwrap_or(Path::new("<repl>")), text)?
            }
            Self::Trusted => match path {
                Some(path) => modules::load_buffer(path, text)?,
                None => modules::load_stdin(text)?,
            },
        };
        Ok(module.prepare()?)
    }
}

struct Session {
    declarations: Declarations,
    document: Option<PathBuf>,
    bindings: BTreeMap<String, (Type, Value)>,
    host: ProcessHost,
    access: Access,
}

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Evaluate,
    Type,
    Effects,
}

// Keep the import spelling and unlinked definitions. Every probe can then
// resolve aliases in the same module, without exposing dependency internals.
#[derive(Clone, Default)]
struct Declarations {
    rows: Vec<(Option<String>, String)>,
    private: BTreeSet<String>,
    packages: BTreeSet<String>,
    calls: BTreeMap<String, Vec<String>>,
}

impl Declarations {
    fn source(&self) -> String {
        self.rows
            .iter()
            .map(|(_, s)| s.as_str())
            .collect::<Vec<_>>()
            .join("\n")
    }

    fn record(&mut self, name: Option<String>, source: &str) {
        if name.is_some() || !self.rows.iter().any(|(_, old)| old == source) {
            self.rows.push((name, source.to_owned()));
        }
    }

    fn install(&mut self, ready: &Ready, forms: &[Tree], source: &str) -> Result<()> {
        // A re-opened portable residual is an ordinary module. Its export
        // list must hide the same definitions as the original envelope.
        let public = ready
            .module_exports
            .as_deref()
            .or_else(|| ready.stage_report().is_some().then(|| ready.public_names()));
        let mut add = |t: &Tree, text: &str| -> Result<()> {
            let name = match t.form()? {
                ("def" | "view" | "effect", [name, ..]) => {
                    let name = binding_name(name)?;
                    if public.is_some_and(|exports| !exports.contains(&name)) {
                        self.private.insert(name.clone());
                    }
                    Some(name)
                }
                ("import", _) => None,
                _ => return Ok(()),
            };
            self.record(name, &text[t.start..t.end]);
            Ok(())
        };
        for t in forms.iter().filter(|t| document_item(t)) {
            add(t, source)?;
        }
        if ready.stage_report().is_none() {
            return Ok(());
        }
        let text = ready
            .unlinked_residual
            .as_deref()
            .unwrap_or_else(|| ready.residual());
        for t in read(text)? {
            add(&t, text)?;
        }
        for origin in ready.origins() {
            if matches!(origin.kind, "lift" | "template") {
                self.packages.insert(origin.name.clone());
            }
            if !origin.calls.is_empty() {
                self.calls.insert(
                    origin.name.clone(),
                    origin
                        .calls
                        .iter()
                        .map(|(name, _, _)| name.clone())
                        .collect(),
                );
            }
        }
        Ok(())
    }

    // Re-entering an export replaces its wrapper. Follow CMTT's call edges
    // from the remaining wrappers so shared packages survive and obsolete
    // bodies cannot constrain subsequent type checks.
    fn replacing(&self, names: &BTreeSet<String>) -> Result<Self> {
        if let Some(name) = names.intersection(&self.private).next() {
            return Err(format!("{name} is private to the generated module").into());
        }
        let mut dead = self.packages.clone();
        let mut work: Vec<_> = self
            .calls
            .keys()
            .filter(|key| !self.packages.contains(*key) && !names.contains(*key))
            .collect();
        while let Some(name) = work.pop() {
            if let Some(edges) = self.calls.get(name) {
                for target in edges {
                    if dead.remove(target) {
                        work.push(target);
                    }
                }
            }
        }
        let keep = |name: &String| !dead.contains(name) && !names.contains(name);
        let mut next = self.clone();
        next.rows.retain(|(name, _)| name.as_ref().is_none_or(keep));
        next.calls.retain(|name, _| keep(name));
        next.private.retain(keep);
        next.packages.retain(keep);
        Ok(next)
    }
}

type Binding = Option<(String, Option<Type>)>;

fn validate_binding(ty: &Type, binding: &Binding) -> Result<()> {
    if let Some((_, expected)) = binding {
        if let Some(expected) = expected.as_ref().filter(|k| *k != ty) {
            return Err(format!(
                "binding expects {}, expression has type {}",
                host::encode_type(expected),
                host::encode_type(ty)
            )
            .into());
        }
        if !ty.portable() {
            return Err("session bindings require a portable value".into());
        }
    }
    Ok(())
}

fn form_parts<'a>(t: &'a Tree, text: &str) -> Result<(&'a Tree, Binding)> {
    let source = |t: &Tree| &text[t.start..t.end];
    match t.form() {
        Ok(("let", [name, value])) => Ok((value, Some((binding_name(name)?, None)))),
        Ok(("let", [name, ty, value])) => {
            let binding = (binding_name(name)?, Some(host::parse_type(source(ty))?));
            Ok((value, Some(binding)))
        }
        _ => Ok((t, None)),
    }
}

impl Session {
    fn new(access: Access) -> Self {
        Self {
            declarations: Declarations::default(),
            document: None,
            bindings: BTreeMap::new(),
            host: ProcessHost::default(),
            access,
        }
    }

    fn invoke(&mut self, ready: &Ready, entry: &str, args: Vec<Value>) -> Result<Value> {
        let run = |host: &mut dyn HostIo| ready.invoke_with_host(entry, &[], args, None, host);
        Ok(match self.access {
            Access::Console => run(&mut console::Console(&mut self.host))?,
            Access::Trusted => run(&mut self.host)?,
        })
    }

    fn prepare(&self, text: String) -> Result<Ready> {
        self.access.prepare(self.document.as_deref(), text)
    }

    fn declare(&mut self, name: Option<String>, t: &Tree, text: &str) -> Result<()> {
        let mut next = self
            .declarations
            .replacing(&name.iter().cloned().collect())?;
        next.record(name, &text[t.start..t.end]);
        self.prepare(next.source())?;
        self.declarations = next;
        Ok(())
    }

    // Only an entire checked envelope may update the session. Existing
    // functions and imports are available to ordinary templates. Session
    // values stay parameters of interaction probes, as for an ordinary def.
    fn stage(&mut self, envelope: &Tree, forms: &[Tree], text: &str) -> Result<()> {
        // The linker also sees previous declarations and imports. Validate
        // these combinations against the newly submitted forms alone.
        let front = |at: &Tree, message: &str| {
            let err = crate::tree::error(at, crate::Kind::FrontError, message);
            crate::diagnostic::annotate(err, "<repl>", text)
        };
        if forms
            .iter()
            .any(|t| matches!(t.form(), Ok(("def" | "view" | "effect" | "export", _))))
        {
            return Err(front(envelope, "staged envelope mixed with other items").into());
        }
        if self
            .declarations
            .rows
            .iter()
            .any(|(name, _)| name.is_none())
            || forms.iter().any(|t| matches!(t.form(), Ok(("import", _))))
        {
            if let Some(lf) = forms.iter().find(|t| matches!(t.form(), Ok(("lf", _)))) {
                return Err(front(lf, "inline LF cannot accompany import or export").into());
            }
        }
        // Determine replacement candidates only. CMTT checks all grammar,
        // types and names before anything is installed.
        let mut names = BTreeSet::new();
        for item in envelope.form()?.1 {
            let defs = match item.form() {
                Ok(("base", defs)) => defs,
                Ok(("emit", _)) => std::slice::from_ref(item),
                _ => continue,
            };
            for def in defs {
                if let Ok((_, [name, ..])) = def.form() {
                    if let Ok(key) = name.atom() {
                        names.insert(key.to_owned());
                    }
                }
            }
        }
        let mut next = self.declarations.replacing(&names)?;
        let mut input = mask_expressions(text, forms.iter().filter(|t| !document_item(t)));
        input.push('\n');
        input.push_str(&next.source());
        let ready = modules::prepare_interaction(
            input,
            matches!(self.access, Access::Console),
            &self.declarations.private,
            self.document.as_deref(),
        )?;
        next.install(&ready, forms, text)?;
        self.declarations = next;
        Ok(())
    }

    fn wrap(&self, entry: &str, ty: &str, body: &str) -> String {
        let declarations = self.declarations.source();
        let params = self
            .bindings
            .iter()
            .map(|(name, (ty, _))| format!("({name} {})", host::encode_type(ty)))
            .collect::<Vec<_>>()
            .join(" ");
        format!("{declarations}\n(def {entry} () ({params}) {ty}\n{body})")
    }

    fn probe(&self, operand: &Tree, text: &str, document: &Path) -> Result<(Ready, String, Type)> {
        if !self.declarations.private.is_empty() {
            modules::check_interaction(operand, &self.declarations.private).map_err(|err| {
                crate::diagnostic::annotate(err, &document.to_string_lossy(), text)
            })?;
        }
        let expr = &text[operand.start..operand.end];
        let mut entry = "__risp_repl".to_owned();
        // Dropping an expression accepts every result type, including closures.
        // Inspect the checked operand without evaluating it.
        let prefix = "(begin (drop ";
        let body = format!("{prefix}{expr}) (unit))");
        let probe = loop {
            if self
                .declarations
                .rows
                .iter()
                .any(|(_, text)| text.contains(&entry))
                || expr.contains(&entry)
                || self.bindings.contains_key(&entry)
            {
                entry.push('_');
                continue;
            }
            let wrapped = self.wrap(&entry, "Unit", &body);
            let expr_start = wrapped.len() - 1 - body.len() + prefix.len();
            match self.prepare(wrapped) {
                // An import without an export list can introduce a name which
                // does not occur in any of the session's declarations.
                Err(e)
                    if e.downcast_ref::<crate::Error>().is_some_and(|e| {
                        e.message.lines().next()
                            == Some(format!("ambiguous import {entry}; choose an alias").as_str())
                    }) =>
                {
                    entry.push('_')
                }
                Err(mut e) => {
                    // Only translate offsets in the original operand. Imported
                    // definitions retain their own source coordinates.
                    if let Some(error) = e.downcast_mut::<crate::Error>() {
                        let local = error.location.as_ref().is_some_and(|loc| {
                            matches!(loc.file.as_str(), "<repl>" | "<stdin>")
                                || self.document.as_deref() == Some(Path::new(&loc.file))
                        });
                        if local && (expr_start..expr_start + expr.len()).contains(&error.offset) {
                            error.offset = operand.start + (error.offset - expr_start);
                            *error = crate::diagnostic::annotate(
                                error.clone(),
                                &document.to_string_lossy(),
                                text,
                            );
                        }
                    }
                    return Err(e);
                }
                Ok(checked) => break checked,
            }
        };
        let ExprNode::Block(stmts, _) = &probe.core.functions()[&entry].body.node else {
            return Err("unexpected checked REPL block".into());
        };
        let [Stmt::Drop(operand)] = stmts.as_slice() else {
            return Err("unexpected checked REPL operand".into());
        };
        let ty = operand.ty.clone();
        Ok((probe, entry, ty))
    }

    fn expression(
        &mut self,
        operand: &Tree,
        text: &str,
        mode: Mode,
        binding: Binding,
        document: &Path,
    ) -> Result<()> {
        let (probe, entry, ty) = self.probe(operand, text, document)?;
        let expr = &text[operand.start..operand.end];
        let spelling = host::encode_type(&ty);
        match mode {
            Mode::Type => {
                println!("{spelling}");
                return Ok(());
            }
            Mode::Effects => {
                println!("{}", probe.effect_scheme(&entry)?);
                return Ok(());
            }
            Mode::Evaluate => {}
        }
        validate_binding(&ty, &binding)?;
        let args = self.bindings.values().map(|(_, v)| v.clone()).collect();
        if !ty.portable() || ty == Type::Unit {
            self.invoke(&probe, &entry, args)?;
            if let Some((name, _)) = binding {
                self.bindings.insert(name, (ty, Value::Unit));
            } else if !ty.portable() {
                println!("<{spelling}>");
            }
        } else {
            let ready = self.prepare(self.wrap(&entry, &spelling, expr))?;
            let value = self.invoke(&ready, &entry, args)?;
            if let Some((name, _)) = binding {
                self.bindings.insert(name, (ty, value));
            } else {
                println!("{}", host::encode(&value)?);
            }
        }
        Ok(())
    }

    fn submit(&mut self, forms: &[Tree], text: &str, mode: Mode) {
        let envelope = forms
            .iter()
            .find(|t| mode == Mode::Evaluate && crate::envelope(t));
        if let Some(stage) = envelope {
            if let Err(e) = self.stage(stage, forms, text) {
                eprintln!("{e}");
                return;
            }
        }
        for t in forms {
            if envelope.is_some() && document_item(t) {
                continue;
            }
            if let Err(e) = self.form(t, text, mode, Path::new("<repl>")) {
                eprintln!("{e}");
            }
        }
    }

    fn form(&mut self, t: &Tree, text: &str, mode: Mode, document: &Path) -> Result<()> {
        if mode == Mode::Evaluate {
            match t.form() {
                Ok((kind @ ("def" | "view" | "effect"), [name, rest @ ..])) => {
                    let name = binding_name(name)?;
                    if !self.declarations.private.is_empty() {
                        if let ("def" | "view", [_, _, _, body]) = (kind, rest) {
                            modules::check_interaction(body, &self.declarations.private)?;
                        }
                    }
                    return self.declare(Some(name), t, text);
                }
                Ok(("import", _)) => return self.declare(None, t, text),
                _ => {}
            }
            let (expr, binding) = form_parts(t, text)?;
            return self.expression(expr, text, mode, binding, document);
        }
        self.expression(t, text, mode, None, document)
    }
}

#[derive(Default)]
struct Input {
    source: String,
    in_string: bool,
    escaped: bool,
}

impl Input {
    // The file grammar spells a newline inside a literal as an escape.
    // Translate physical newlines only inside REPL strings, respecting comments.
    fn push(&mut self, line: &str) {
        let mut comment = false;
        for c in line.chars() {
            if comment {
                self.source.push(c);
            } else if self.in_string && c == '\n' {
                if self.escaped {
                    self.source.pop();
                    self.escaped = false;
                } else {
                    self.source.push_str("\\n");
                }
            } else {
                self.source.push(c);
                if self.in_string && self.escaped {
                    self.escaped = false;
                } else if self.in_string && c == '\\' {
                    self.escaped = true;
                } else if c == '"' {
                    self.in_string = !self.in_string;
                } else if !self.in_string && c == ';' {
                    comment = true;
                }
            }
        }
    }
}

pub fn run() -> Result<()> {
    interactions(Session::new(Access::Trusted))
}

/// Default editor sessions can use the console and embedded standard modules.
pub fn run_editor(source_name: &Path, snapshot: String) -> Result<()> {
    run_buffer(source_name, snapshot, Access::Console)
}

/// Only a separately approved run may use the ordinary REPL's full host.
pub fn run_trusted_editor(source_name: &Path, snapshot: &Path) -> Result<()> {
    run_buffer(
        source_name,
        std::fs::read_to_string(snapshot)?,
        Access::Trusted,
    )
}

fn run_buffer(source_name: &Path, snapshot: String, access: Access) -> Result<()> {
    let (mut session, _, source, expressions) = editor_source(source_name, snapshot, access)?;
    for t in expressions {
        session
            .form(&t, &source, Mode::Evaluate, source_name)
            .map_err(|e| {
                let line = source[..t.start].bytes().filter(|b| *b == b'\n').count() + 1;
                format!(
                    "{}:{line}: while evaluating a top-level form\n{e}",
                    source_name.display()
                )
            })?;
    }
    interactions(session)
}

fn document_item(t: &Tree) -> bool {
    crate::envelope(t)
        || matches!(
            t.form(),
            Ok(("def" | "view" | "effect" | "import" | "export" | "lf", _))
        )
}

// Preserve source byte positions even when expressions precede the
// declarations or contain multibyte text.
fn mask_expressions<'a>(source: &str, expressions: impl Iterator<Item = &'a Tree>) -> String {
    let mut module = source.as_bytes().to_vec();
    for t in expressions {
        for byte in &mut module[t.start..t.end] {
            if *byte != b'\n' {
                *byte = b' ';
            }
        }
    }
    String::from_utf8(module).expect("masked whole UTF-8 spans")
}

fn editor_source(
    source_name: &Path,
    source: String,
    access: Access,
) -> Result<(Session, Ready, String, Vec<Tree>)> {
    let source = modules::mask_shebang(source);
    let label = source_name.to_string_lossy();
    let (declarations, expressions): (Vec<_>, Vec<_>) = read(&source)
        .map_err(|e| crate::diagnostic::annotate(e, &label, &source))?
        .into_iter()
        .partition(document_item);

    let module = mask_expressions(&source, expressions.iter());
    let ready = access.prepare(Some(source_name), module)?;
    let mut session = Session::new(access);
    if matches!(access, Access::Trusted) {
        session.document =
            Some(std::fs::canonicalize(source_name).unwrap_or_else(|_| source_name.to_owned()));
    }
    session
        .declarations
        .install(&ready, &declarations, &source)?;
    Ok((session, ready, source, expressions))
}

fn interactions(mut session: Session) -> Result<()> {
    let stdin = io::stdin();
    let interactive = stdin.is_terminal();
    let mut input = Input::default();
    let mut mode = Mode::Evaluate;
    loop {
        if interactive {
            eprint!(
                "{}",
                if input.source.is_empty() {
                    "risp> "
                } else {
                    "....> "
                }
            );
            io::stderr().flush()?;
        }
        let mut line = String::new();
        if session.host.read_command_line(&mut line)? == 0 {
            if !input.source.is_empty() {
                return Err("unexpected end of REPL input inside a form".into());
            }
            return Ok(());
        }
        let line = line
            .strip_suffix("\r\n")
            .map(|s| format!("{s}\n"))
            .unwrap_or(line);
        if input.source.is_empty() && line.trim_start().starts_with(':') {
            let command_line = line.trim_start();
            let (command, arg) = command_line
                .split_once(char::is_whitespace)
                .unwrap_or((command_line, ""));
            match command {
                ":quit" if arg.trim().is_empty() => return Ok(()),
                ":help" if arg.trim().is_empty() => {
                    println!("{HELP}");
                    continue;
                }
                ":reset" if arg.trim().is_empty() => {
                    let document = session.document.take();
                    session = Session::new(session.access);
                    session.document = document;
                    continue;
                }
                ":type" | ":effects" if !arg.trim().is_empty() => {
                    mode = if command == ":type" {
                        Mode::Type
                    } else {
                        Mode::Effects
                    };
                    input.push(arg);
                }
                _ => {
                    eprintln!("unknown or incomplete REPL command; enter :help");
                    continue;
                }
            }
        } else {
            input.push(&line);
        }
        match read(&input.source) {
            Err(e)
                if matches!(
                    e.message.as_str(),
                    "unclosed list" | "unclosed string literal"
                ) =>
            {
                continue
            }
            Err(e) => eprintln!(
                "{}",
                crate::diagnostic::annotate(e, "<repl>", &input.source)
            ),
            Ok(forms) if mode != Mode::Evaluate && forms.len() != 1 => {
                eprintln!("expected one expression")
            }
            Ok(forms) => session.submit(&forms, &input.source, mode),
        }
        input = Input::default();
        mode = Mode::Evaluate;
    }
}
