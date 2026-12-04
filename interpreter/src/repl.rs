//! Evaluate interactive forms with the same linker, type checker and host as scripts.
use crate::{host, modules, ProcessHost, Ready, Type, Value};
use risp_kernel::{binding_name, read, ExprNode, Stmt, Tree};
use std::collections::BTreeMap;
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

#[derive(Default)]
struct Session {
    declarations: Vec<(Option<String>, String)>,
    bindings: BTreeMap<String, (Type, Value)>,
    host: ProcessHost,
}

#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Evaluate,
    Type,
    Effects,
}

fn prepare(text: String) -> Result<Ready> {
    Ok(modules::load_stdin(text)?.prepare()?)
}

fn declaration_source(declarations: &[(Option<String>, String)]) -> String {
    declarations
        .iter()
        .map(|(_, s)| s.as_str())
        .collect::<Vec<_>>()
        .join("\n")
}

impl Session {
    fn declare(&mut self, name: Option<String>, source: &str) -> Result<()> {
        let mut declarations = self.declarations.clone();
        if let Some(i) = declarations.iter().position(|(n, text)| {
            (name.is_some() && *n == name) || (name.is_none() && text == source)
        }) {
            declarations[i] = (name, source.to_owned());
        } else {
            declarations.push((name, source.to_owned()));
        }
        prepare(declaration_source(&declarations))?;
        self.declarations = declarations;
        Ok(())
    }

    fn expression(
        &mut self,
        expr: &str,
        mode: Mode,
        binding: Option<(String, Option<Type>)>,
    ) -> Result<()> {
        let declarations = declaration_source(&self.declarations);
        let mut entry = "__risp_repl".to_owned();
        let params = self
            .bindings
            .iter()
            .map(|(name, (ty, _))| format!("({name} {})", host::encode_type(ty)))
            .collect::<Vec<_>>()
            .join(" ");
        let wrap = |entry: &str, ty: &str, body: &str| {
            format!("{declarations}\n(def {entry} () ({params}) {ty}\n{body})")
        };
        // Dropping an expression accepts every result type, including closures.
        // Inspect the checked operand, then run exactly one invocation.
        let body = format!("(begin (drop {expr}) (unit))");
        let probe = loop {
            if declarations.contains(&entry)
                || expr.contains(&entry)
                || self.bindings.contains_key(&entry)
            {
                entry.push('_');
                continue;
            }
            match prepare(wrap(&entry, "Unit", &body)) {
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
                checked => break checked?,
            }
        };
        let ExprNode::Block(stmts, _) = &probe.core.functions()[&entry].body.node else {
            return Err("unexpected checked REPL block".into());
        };
        let [Stmt::Drop(operand)] = stmts.as_slice() else {
            return Err("unexpected checked REPL operand".into());
        };
        let ty = operand.ty.clone();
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
        if let Some((_, expected)) = &binding {
            if let Some(expected) = expected.as_ref().filter(|k| **k != ty) {
                return Err(format!(
                    "binding expects {}, expression has type {spelling}",
                    host::encode_type(expected)
                )
                .into());
            }
            if !ty.portable() {
                return Err("session bindings require a portable value".into());
            }
        }
        let args = self.bindings.values().map(|(_, v)| v.clone()).collect();
        if !ty.portable() || ty == Type::Unit {
            probe.invoke_with_host(&entry, &[], args, None, &mut self.host)?;
            if let Some((name, _)) = binding {
                self.bindings.insert(name, (ty, Value::Unit));
            } else if !ty.portable() {
                println!("<{spelling}>");
            }
        } else {
            let ready = prepare(wrap(&entry, &spelling, expr))?;
            let value = ready.invoke_with_host(&entry, &[], args, None, &mut self.host)?;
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
                Ok(("def" | "view", [name, ..])) => {
                    return self.declare(Some(binding_name(name)?), source(t))
                }
                Ok(("import", _)) => return self.declare(None, source(t)),
                Ok(("let", [name, value])) => {
                    return self.expression(source(value), mode, Some((binding_name(name)?, None)));
                }
                Ok(("let", [name, ty, value])) => {
                    let binding = (binding_name(name)?, Some(host::parse_type(source(ty))?));
                    return self.expression(source(value), mode, Some(binding));
                }
                _ => {}
            }
        }
        self.expression(source(t), mode, None)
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
    interactions(Session::default())
}

/// Load one editor buffer, then let interactions use the same definitions and host.
/// The launcher starts this process in the document's directory so subsequent
/// interactions and program I/O resolve relative paths exactly as they do during Run.
pub fn run_editor(source_name: &Path, snapshot: &Path) -> Result<()> {
    let session = load_editor_buffer(source_name, std::fs::read_to_string(snapshot)?)?;
    interactions(session)
}

fn load_editor_buffer(source_name: &Path, source: String) -> Result<Session> {
    let source = modules::mask_shebang(source);
    let label = source_name.to_string_lossy();
    let (declarations, expressions): (Vec<_>, Vec<_>) = read(&source)
        .map_err(|e| crate::diagnostic::annotate(e, &label, &source))?
        .into_iter()
        .partition(|t| {
            matches!(
                t.form(),
                Ok(("def" | "view" | "import" | "export" | "lf" | "staged", _))
            )
        });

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
    let ready = modules::load_buffer(source_name, module)?.prepare()?;
    let mut session = Session::default();
    // Staged definitions become ordinary functions only after preparation.
    // For ordinary programs keep the import declarations, including aliases,
    // so expressions in the editor share the document's vocabulary.
    let (declaration_text, forms) = if declarations
        .iter()
        .any(|t| matches!(t.form(), Ok(("staged", _))))
    {
        (ready.residual(), read(ready.residual())?)
    } else {
        (source.as_str(), declarations)
    };
    for t in forms {
        let name = match t.form()? {
            ("def" | "view", [name, ..]) => Some(binding_name(name)?),
            ("import", _) => None,
            _ => continue,
        };
        session
            .declarations
            .push((name, declaration_text[t.start..t.end].to_owned()));
    }
    for t in expressions {
        session.form(&t, &source, Mode::Evaluate).map_err(|e| {
            let line = source[..t.start].bytes().filter(|b| *b == b'\n').count() + 1;
            format!("{label}:{line}: while evaluating a top-level form\n{e}")
        })?;
    }
    Ok(session)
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
                    session = Session::default();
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
