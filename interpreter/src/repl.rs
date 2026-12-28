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
use std::path::Path;

type Result<T> = std::result::Result<T, Box<dyn Error>>;
const HELP: &str = "Enter an expression, a def, a view, an import, or (let name [Type] expression).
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
    declarations: Vec<(Option<String>, String)>,
    private_helpers: BTreeSet<String>,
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

fn declaration_source(declarations: &[(Option<String>, String)]) -> String {
    declarations
        .iter()
        .map(|(_, s)| s.as_str())
        .collect::<Vec<_>>()
        .join("\n")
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
            declarations: Vec::new(),
            private_helpers: BTreeSet::new(),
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

    fn declare(&mut self, name: Option<String>, source: &str) -> Result<()> {
        let mut declarations = self.declarations.clone();
        if let Some(i) = declarations.iter().position(|(n, text)| {
            (name.is_some() && *n == name) || (name.is_none() && text == source)
        }) {
            declarations[i] = (name, source.to_owned());
        } else {
            declarations.push((name, source.to_owned()));
        }
        self.access
            .prepare(None, declaration_source(&declarations))?;
        self.declarations = declarations;
        Ok(())
    }

    fn wrap(&self, entry: &str, ty: &str, body: &str) -> String {
        let declarations = declaration_source(&self.declarations);
        let params = self
            .bindings
            .iter()
            .map(|(name, (ty, _))| format!("({name} {})", host::encode_type(ty)))
            .collect::<Vec<_>>()
            .join(" ");
        format!("{declarations}\n(def {entry} () ({params}) {ty}\n{body})")
    }

    fn probe(
        &self,
        operand: &Tree,
        text: &str,
        document: Option<&Path>,
    ) -> Result<(Ready, String, Type)> {
        if !self.private_helpers.is_empty() {
            modules::check_interaction(operand, &self.private_helpers).map_err(|err| {
                if let Some(file) = document {
                    crate::diagnostic::annotate(err, &file.to_string_lossy(), text)
                } else {
                    err
                }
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
            match self.access.prepare(None, wrapped) {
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
                    if let (Some(file), Some(error)) = (document, e.downcast_mut::<crate::Error>())
                    {
                        if error
                            .location
                            .as_ref()
                            .is_some_and(|loc| loc.file == "<repl>")
                            && (expr_start..expr_start + expr.len()).contains(&error.offset)
                        {
                            error.offset = operand.start + (error.offset - expr_start);
                            *error = crate::diagnostic::annotate(
                                error.clone(),
                                &file.to_string_lossy(),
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
    ) -> Result<()> {
        let (probe, entry, ty) = self.probe(operand, text, None)?;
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
            let ready = self
                .access
                .prepare(None, self.wrap(&entry, &spelling, expr))?;
            let value = self.invoke(&ready, &entry, args)?;
            if let Some((name, _)) = binding {
                self.bindings.insert(name, (ty, value));
            } else {
                println!("{}", host::encode(&value)?);
            }
        }
        Ok(())
    }

    fn form(&mut self, t: &Tree, text: &str, mode: Mode) -> Result<()> {
        let source = |t: &Tree| &text[t.start..t.end];
        if mode == Mode::Evaluate {
            match t.form() {
                Ok((kind @ ("def" | "view" | "effect"), [name, rest @ ..])) => {
                    let name = binding_name(name)?;
                    if self.private_helpers.contains(&name) {
                        return Err(format!("{name} is private to the generated module").into());
                    }
                    if !self.private_helpers.is_empty() {
                        if let ("def" | "view", [_, _, _, body]) = (kind, rest) {
                            modules::check_interaction(body, &self.private_helpers)?;
                        }
                    }
                    return self.declare(Some(name), source(t));
                }
                Ok(("import", _)) => return self.declare(None, source(t)),
                _ => {}
            }
            let (expr, binding) = form_parts(t, text)?;
            return self.expression(expr, text, mode, binding);
        }
        self.expression(t, text, mode, None)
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
        session.form(&t, &source, Mode::Evaluate).map_err(|e| {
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

    // Preserve byte positions and line breaks so the module checker reports
    // errors against the document even when expressions precede its definitions.
    let mut module = source.as_bytes().to_vec();
    for t in &expressions {
        for byte in &mut module[t.start..t.end] {
            if *byte != b'\n' {
                *byte = b' ';
            }
        }
    }
    let module = String::from_utf8(module).expect("masked whole UTF-8 spans");
    let ready = access.prepare(Some(source_name), module)?;
    let mut session = Session::new(access);
    // Staged definitions become ordinary functions only after preparation.
    // For ordinary programs keep the import declarations, including aliases,
    // so expressions in the editor share the document's vocabulary.
    let (declaration_text, forms) = if ready.stage_report().is_some() {
        // The synthetic probe links all residual definitions so generated
        // wrappers can call their helpers. Only the wrappers and base names
        // should be visible to expressions and later user definitions.
        session.private_helpers = ready
            .origins()
            .iter()
            .filter(|origin| matches!(origin.kind, "lift" | "template"))
            .map(|origin| origin.name.clone())
            .collect();
        (ready.residual(), read(ready.residual())?)
    } else {
        (source.as_str(), declarations)
    };
    for t in forms {
        let name = match t.form()? {
            ("def" | "view" | "effect", [name, ..]) => Some(binding_name(name)?),
            ("import", _) => None,
            _ => continue,
        };
        session
            .declarations
            .push((name, declaration_text[t.start..t.end].to_owned()));
    }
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
                    session = Session::new(session.access);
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
            Ok(forms) => {
                for t in forms {
                    if let Err(e) = session.form(&t, &input.source, mode) {
                        eprintln!("{e}");
                    }
                }
            }
        }
        input = Input::default();
        mode = Mode::Evaluate;
    }
}
