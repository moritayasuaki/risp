//! Safe Rust translation of the prepared, resolved Risp core (Compiler §8).
#![forbid(unsafe_code)]
use risp_kernel::{
    Actual, Arm, Datum, Error, Expr, ExprNode, Function, Kind, Mode, Place, Ready, Result,
    Scrutinee, Stmt, Type, Value, View,
};
use std::collections::BTreeMap;
use std::fmt::Write;

mod handlers;
mod lists;
mod pure_ops;

const PRELUDE: &str = include_str!("prelude.in");
const HOST: &str = include_str!("host.in");
const HOST_IO: &str = include_str!("../../kernel/src/host_io.rs");

/// Risp operation name and its corresponding host method.
fn host_method(op: &str) -> Option<&'static str> {
    Some(match op.strip_prefix("try-").unwrap_or(op) {
        "print" => "print",
        "eprint" => "eprint",
        "read-line" => "read_line",
        "next-line" => "next_line",
        "read-file" => "read_file",
        "write-file" => "write_file",
        "signal-pending" => "signal_pending",
        "list-dir" => "list_dir",
        "env-get" => "env_get",
        "http-transport" => "http_transport",
        "sqlite-transport" => "sqlite_transport",
        "run-process" => "run_process",
        "read-file-bytes" => "read_file_bytes",
        "write-file-bytes" => "write_file_bytes",
        "read-stdin-bytes" => "read_stdin_bytes",
        "write-stdout-bytes" => "write_stdout_bytes",
        "write-stderr-bytes" => "write_stderr_bytes",
        "run-pipeline" => "run_pipeline",
        "pipeline-bytes" => "pipeline_bytes",
        "copy-file" => "copy_file",
        "rename-path" => "rename_path",
        "remove-file" => "remove_file",
        "make-dir" => "make_dir",
        "remove-dir" => "remove_dir",
        "glob" => "glob",
        "file-info" => "file_info",
        "path-within" => "path_within",
        "replace-copy" => "replace_copy",
        "unix-time" => "unix_time",
        "sleep-ms" => "sleep_ms",
        "append-file" => "append_file",
        "temp-file" => "temp_file",
        "run-process-with" => "run_process_with",
        _ => return None,
    })
}

fn invalid(message: &str) -> Error {
    Error::new(
        Kind::RuntimeFault,
        0,
        format!("invalid compiler IR: {}", message),
    )
}

fn place(p: &Place) -> String {
    let mut name = format!("x{}", p.root);
    for i in &p.fields {
        write!(name, ".{}", i).unwrap();
    }
    name
}

fn datum(d: &Datum) -> String {
    d.render("make_cons(", ", ", ")", |v, out| match v {
        Datum::Nil => out.push_str("Dat::Nil"),
        Datum::Bool(b) => write!(out, "Dat::Bool({b})").unwrap(),
        Datum::Num(n) => write!(out, "Dat::Num({n}u32)").unwrap(),
        Datum::Sym(s) => write!(out, "Dat::Sym(Sym({s:?}))").unwrap(),
        Datum::Cons(..) => unreachable!(),
    })
}

/// A stable Rust spelling for every Unicode scalar, independent of the
/// Unicode version used by the host compiler's Debug implementation.
fn rust_string(text: &str) -> String {
    let mut out = String::from("\"");
    for ch in text.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            ' '..='~' => out.push(ch),
            _ => write!(out, "\\u{{{:x}}}", ch as u32).unwrap(),
        }
    }
    out.push('"');
    out
}

fn constant(v: &Value) -> Result<String> {
    Ok(match v {
        Value::Unit => "()".into(),
        Value::Bool(b) => b.to_string(),
        Value::I64(n) => format!("{n}i64"),
        Value::F64(n) => format!("f64::from_bits({}u64)", n.value().to_bits()),
        Value::Date(d) => format!("numbers::Date::parse(\"{d}\").expect(\"checked date\")"),
        Value::U32(n) => format!("{}u32", n),
        Value::Symbol(s) => format!("Sym({:?})", s),
        Value::Json(j) => format!(
            "formats::parse({}).expect(\"checked JSON constant\")",
            rust_string(&j.encode())
        ),
        Value::Bytes(b) => format!("Vec::<u8>::from({b:?})"),
        Value::String(s) => format!("String::from({})", rust_string(s)),
        Value::Datum(d) => datum(d),
        Value::List(xs) => format!(
            "vec![{}]",
            xs.iter()
                .map(constant)
                .collect::<Result<Vec<_>>>()?
                .join(", ")
        ),
        Value::Map(xs) => {
            let pairs = xs
                .iter()
                .map(|(k, v)| {
                    Ok(format!(
                        "(String::from({}), {})",
                        rust_string(k),
                        constant(v)?
                    ))
                })
                .collect::<Result<Vec<_>>>()?;
            format!("std::collections::BTreeMap::from([{}])", pairs.join(", "))
        }
        Value::Success(v) => format!("Ok::<_, String>({})", constant(v)?),
        Value::Failure(msg) => format!("Err(String::from({}))", rust_string(msg)),
        Value::Pair(a, b) => format!("({}, {})", constant(a)?, constant(b)?),
        _ => return Err(invalid("nonportable literal")),
    })
}

// A direct call whose result is returned unchanged can reuse its invocation frame.
fn tail_calls(name: &str, e: &Expr) -> bool {
    match &e.node {
        ExprNode::Call(target, _, _) => target == name,
        ExprNode::If(_, yes, no) => tail_calls(name, yes) || tail_calls(name, no),
        ExprNode::Block(_, last) => tail_calls(name, last),
        _ => false,
    }
}

fn tuple(values: &[String]) -> String {
    if values.is_empty() {
        "()".into()
    } else {
        format!("({},)", values.join(", "))
    }
}

struct Emitter<'a> {
    globals: BTreeMap<&'a str, usize>,
    views: BTreeMap<&'a str, usize>,
    operations: BTreeMap<String, usize>,
    generics: &'a [(String, bool)],
    next_temp: usize,
    host_io: bool,
    restricted_sites: bool,
    closures: bool,
    continuations: bool,
    collections: bool,
    record_streams: bool,
}

impl<'a> Emitter<'a> {
    fn new(module: &'a Ready) -> Self {
        let mut functions: Vec<_> = module.functions().iter().collect();
        functions.sort_by_key(|(_, f)| f.body.offset);
        let globals = functions
            .into_iter()
            .enumerate()
            .map(|(i, (name, _))| (name.as_str(), i))
            .collect();
        Self {
            globals,
            views: module
                .views()
                .keys()
                .enumerate()
                .map(|(i, n)| (n.as_str(), i))
                .collect(),
            operations: BTreeMap::new(),
            generics: &[],
            next_temp: 0,
            closures: module.uses_closures() || module.uses_deferred_resumption(),
            continuations: module.uses_continuations(),
            collections: module.uses_collections(),
            record_streams: false,
            restricted_sites: false,
            host_io: module.uses_continuations()
                || (module.uses_host_extension()
                    && module
                        .functions()
                        .keys()
                        .any(|name| module.may_perform_io(name))),
        }
    }

    fn temp(&mut self) -> String {
        let name = format!("tmp{}", self.next_temp);
        self.next_temp += 1;
        name
    }

    fn ty(&self, t: &Type) -> Result<String> {
        Ok(match t {
            Type::Unit => "()".into(),
            Type::Bool => "bool".into(),
            Type::U32 => "u32".into(),
            Type::I64 => "i64".into(),
            Type::F64 => "f64".into(),
            Type::Date => "numbers::Date".into(),
            Type::Symbol => "Sym".into(),
            Type::String => "String".into(),
            Type::Bytes => "Vec<u8>".into(),
            Type::Json => "formats::Json".into(),
            Type::Datum => "Dat".into(),
            Type::Outcome(t) => format!("Result<{}, String>", self.ty(t)?),
            Type::List(t) => format!("Vec<{}>", self.ty(t)?),
            Type::Map(t) => format!("std::collections::BTreeMap<String, {}>", self.ty(t)?),
            Type::Pair(a, b) => format!("({}, {})", self.ty(a)?, self.ty(b)?),
            Type::Cont(a, r) => format!("Continuation<{}, {}>", self.ty(a)?, self.ty(r)?),
            Type::Fn(inputs, r) => {
                let params = inputs.iter().map(|t| self.ty(t)).collect::<Result<_>>()?;
                let signature = format!(
                    "({}) -> {}",
                    self.with_host(params, self.host_ty()),
                    self.result_ty(self.ty(r)?)
                );
                if self.closures {
                    format!("std::rc::Rc<dyn Fn{signature}>")
                } else {
                    format!("fn{signature}")
                }
            }
            Type::Var(name) => {
                let i = self
                    .generics
                    .iter()
                    .position(|(n, _)| n == name)
                    .ok_or_else(|| invalid("unresolved type parameter"))?;
                format!("T{}", i)
            }
        })
    }

    /// Append the borrow of the host after all source arguments. Evaluating a
    /// nested argument can call the same host before the outer borrow starts.
    fn with_host(&self, mut parts: Vec<String>, host: &str) -> String {
        if self.host_io {
            parts.push(host.to_owned());
        }
        parts.join(", ")
    }

    fn host_ty(&self) -> &'static str {
        if self.continuations {
            "&mut ControlRun<'_>"
        } else {
            "&mut dyn HostIo"
        }
    }

    fn io_receiver(&self) -> &'static str {
        if self.continuations {
            "host.io"
        } else {
            "host"
        }
    }

    fn start_control(&self, source: &mut String) {
        if self.continuations {
            source.push_str("    let host = &mut ControlRun::new(host);\n");
        }
    }

    fn result_ty(&self, ty: String) -> String {
        if self.host_io {
            format!("std::io::Result<{ty}>")
        } else {
            ty
        }
    }

    fn call(&self, target: &str, args: Vec<String>) -> String {
        let args = self.with_host(args, "host");
        if self.host_io {
            format!("{target}({args})?")
        } else {
            format!("{target}({args})")
        }
    }

    fn types(&self, ts: &[Type]) -> Result<String> {
        let items = ts.iter().map(|t| self.ty(t)).collect::<Result<Vec<_>>>()?;
        Ok(items.join(", "))
    }

    fn item(&self, name: &str, ts: &[Type]) -> Result<String> {
        let id = self
            .globals
            .get(name)
            .ok_or_else(|| invalid("unresolved global"))?;
        Ok(if ts.is_empty() {
            format!("g{}", id)
        } else {
            format!("g{}::<{}>", id, self.types(ts)?)
        })
    }

    fn function(&mut self, name: &str, f: &'a Function) -> Result<String> {
        let sig = &f.signature;
        self.generics = &sig.generics;
        let bounds = sig
            .generics
            .iter()
            .enumerate()
            .map(|(i, (_, copy))| {
                let bound = match (self.closures, copy) {
                    (true, true) => ": Clone + 'static",
                    (true, false) if self.collections => ": Clone + 'static",
                    (true, false) => ": 'static",
                    (false, true) => ": Copy",
                    (false, false) if self.collections => ": Clone",
                    (false, false) => "",
                };
                format!("T{i}{bound}")
            })
            .collect::<Vec<_>>();
        let params = sig
            .params
            .iter()
            .map(|p| {
                let mutable = if p.mode == Mode::Mut { "mut " } else { "" };
                let borrow = if p.mode == Mode::Shared { "&" } else { "" };
                Ok(format!(
                    "{}x{}: {}{}",
                    mutable,
                    p.id,
                    borrow,
                    self.ty(&p.ty)?
                ))
            })
            .collect::<Result<Vec<_>>>()?;
        let generics = if bounds.is_empty() {
            String::new()
        } else {
            format!("<{}>", bounds.join(", "))
        };
        let looped = self.host_io
            && sig.generics.is_empty()
            && sig.params.iter().all(|p| p.mode == Mode::Owned)
            && tail_calls(name, &f.body);
        let body = self.expr_in(&f.body, looped.then_some(name))?;
        let body = if self.host_io {
            format!("Ok({body})")
        } else {
            body
        };
        let body = if looped {
            let params = tuple(
                &sig.params
                    .iter()
                    .map(|p| format!("x{}", p.id))
                    .collect::<Vec<_>>(),
            );
            format!(
                "let mut next = {params};\n    'recur: loop {{ let {params} = next; break 'recur {body}; }}"
            )
        } else {
            body
        };
        Ok(format!(
            "\nfn {}{}({}) -> {} {{\n    {}\n}}\n",
            self.item(name, &[])?,
            generics,
            self.with_host(params, &format!("host: {}", self.host_ty())),
            self.result_ty(self.ty(&sig.result)?),
            body
        ))
    }

    fn exprs(&mut self, xs: &[Expr]) -> Result<Vec<String>> {
        xs.iter().map(|x| self.expr(x)).collect()
    }

    fn request_site(&self, offset: usize) -> String {
        if self.restricted_sites {
            format!("{}.set_request_site({offset}); ", self.io_receiver())
        } else {
            String::new()
        }
    }

    fn primitive(&mut self, op: &str, xs: &[Expr], offset: usize, ty: &Type) -> Result<String> {
        if let ("@after", [transfer, action]) = (op, xs) {
            let tmp = self.temp();
            let reply = self.expr(transfer)?;
            let callback = self.expr(action)?;
            return Ok(format!(
                "{{ let {tmp} = {reply}; let action = {callback}; host.defer(action)?; {tmp} }}"
            ));
        }
        if let Some(name) = op.strip_prefix("@perform:") {
            return self.perform(name, xs);
        }
        if let Some(names) = op.strip_prefix("@handle:") {
            return self.handle(names, xs);
        }
        if let Some(operation) = risp_kernel::ListOp::from_name(op) {
            return self.list_operation(operation, xs);
        }
        if let Some(fmt) = risp_kernel::RecordFormat::operation(op) {
            self.record_streams = true;
            let [path, cb] = xs else {
                return Err(invalid("invalid stream operands"));
            };
            let Type::Fn(_, res) = &cb.ty else {
                return Err(invalid("missing record callback"));
            };
            let path = self.expr(path)?;
            let callback = self.expr(cb)?;
            let next = match fmt {
                risp_kernel::RecordFormat::Csv => "csv",
                risp_kernel::RecordFormat::Array => "array",
                risp_kernel::RecordFormat::Ndjson => "ndjson",
            };
            let body = if **res == Type::Unit {
                "f(row, host)?; Ok(true)"
            } else {
                "f(row, host)"
            };
            let finish = if op.starts_with("try-") {
                "risp_host::outcome(result)".into()
            } else {
                format!("risp_io(result, {op:?}, {offset})?")
            };
            let site = self.request_site(offset);
            let io = self.io_receiver();
            return Ok(format!(
                "{{ let p = {path}; let f = {callback}; {site}let file = {io}.open_read(&p); let result = record_stream::visit(file, record_stream::Records::{next}, |row| -> std::io::Result<bool> {{ {body} }})?; {finish} }}"
            ));
        }
        if let Some(method) = host_method(op) {
            // Materialize effectful arguments before borrowing the host receiver.
            let mut bindings = String::new();
            let mut args = Vec::with_capacity(xs.len());
            for x in xs {
                let value = self.expr(x)?;
                let param = self.temp();
                write!(bindings, "let {param} = {value}; ").unwrap();
                args.push(format!("&{param}"));
            }
            if method == "sqlite_transport" {
                args.push("service_codec::SQLITE_REQUEST".into());
            }
            let method_call = format!("{}.{method}({})", self.io_receiver(), args.join(", "));
            bindings.push_str(&self.request_site(offset));
            let optional = matches!(method, "next_line" | "env_get");
            let call = if op.starts_with("try-") {
                let result = if optional {
                    format!("{method_call}.map(risp_line_pair)")
                } else {
                    method_call
                };
                format!("risp_host::outcome({result})")
            } else {
                let call = format!("risp_io({method_call}, {op:?}, {offset})?");
                if optional {
                    format!("risp_line_pair({call})")
                } else {
                    call
                }
            };
            return Ok(if bindings.is_empty() {
                call
            } else {
                format!("{{ {bindings}{call} }}")
            });
        }
        let args = if let Some(p) = risp_kernel::collection_read(op, xs) {
            let mut args = vec![format!("&{}", place(p))];
            args.extend(self.exprs(&xs[1..])?);
            return pure_ops::emit(op, &args, true)
                .ok_or_else(|| invalid("unknown collection read"));
        } else {
            self.exprs(xs)?
        };
        match (op, args.as_slice()) {
            ("#success", [v]) => return Ok(format!("Ok::<_, String>({v})")),
            ("#failure", [v]) => return Ok(format!("<{}>::Err({v})", self.ty(ty)?)),
            ("#tagged", [v]) => {
                return Ok(format!(
                    "{{ let (flag, (item, error)) = {v}; if flag {{ Ok(item) }} else {{ Err(error) }} }}"
                ));
            }
            ("#checked", [v, msg]) => {
                return Ok(format!(
                    "{{ let (flag, item) = {v}; let error = {msg}; if flag {{ Ok(item) }} else {{ Err(error) }} }}"
                ));
            }
            _ => {}
        }
        if op == "list" || op == "map-empty" {
            let text = if op == "list" {
                format!("vec![{}]", args.join(", "))
            } else {
                "std::collections::BTreeMap::new()".to_owned()
            };
            return Ok(format!("{{ let xs: {} = {text}; xs }}", self.ty(ty)?));
        }
        if let Some(text) =
            pure_ops::emit(op, &args, false).or_else(|| crate::format_ops::emit(op, &args))
        {
            return Ok(text);
        }
        if risp_kernel::is_numeric_op(op) {
            return Ok(format!(
                "numbers::{}({})",
                op.replace('-', "_"),
                args.join(", ")
            ));
        }
        let args = args.join(", ");
        if op == "pair" {
            return Ok(format!("({args})"));
        }
        let f = match op {
            "cons" => "make_cons",
            "bool->datum" => "Dat::Bool",
            "u32->datum" => "Dat::Num",
            "symbol->datum" => "Dat::Sym",
            "add" => "add32",
            "is-zero" => "is_zero",
            "symbol-equal" => "sym_eq",
            _ => return Err(invalid("unknown primitive")),
        };
        Ok(format!("{f}({args})"))
    }

    fn read_place(&self, code: String, copy: bool, ty: &Type) -> String {
        fn needs_clone(ty: &Type) -> bool {
            match ty {
                Type::Fn(..) | Type::Var(_) => true,
                Type::Pair(a, b) => needs_clone(a) || needs_clone(b),
                _ => false,
            }
        }
        if copy && (!ty.copyable(self.generics) || (self.closures && needs_clone(ty))) {
            format!("{code}.clone()")
        } else {
            code
        }
    }

    fn expr(&mut self, e: &Expr) -> Result<String> {
        self.expr_in(e, None)
    }

    fn expr_in(&mut self, e: &Expr, tail: Option<&str>) -> Result<String> {
        Ok(match &e.node {
            ExprNode::Literal(v) => constant(v)?,
            ExprNode::Place(p, copy) => self.read_place(place(p), *copy, &e.ty),
            ExprNode::Primitive(op, xs) => self.primitive(op, xs, e.offset, &e.ty)?,
            ExprNode::ForEach(id, seq, body) => format!(
                "for x{id} in {} {{ {}; }}",
                self.expr(seq)?,
                self.expr(body)?
            ),
            ExprNode::If(c, y, n) => format!(
                "if ({}) {{ {} }} else {{ {} }}",
                self.expr(c)?,
                self.expr_in(y, tail)?,
                self.expr_in(n, tail)?
            ),
            ExprNode::Block(stmts, result) => {
                let label = stmts
                    .iter()
                    .any(|s| matches!(s, Stmt::BindOk(..)))
                    .then(|| self.temp());
                let mut block = label
                    .as_ref()
                    .map_or_else(|| "{\n".to_owned(), |name| format!("'{name}: {{\n"));
                for stmt in stmts {
                    writeln!(block, "    {}", self.stmt(stmt, label.as_deref())?).unwrap();
                }
                write!(block, "    {}\n}}", self.expr_in(result, tail)?).unwrap();
                block
            }
            ExprNode::Load(id) => self.read_place(format!("(*x{id})"), true, &e.ty),
            ExprNode::Call(name, types, xs) => {
                let args = xs
                    .iter()
                    .map(|a| match a {
                        Actual::Owned(e) => self.expr(e),
                        Actual::Share(p) => Ok(format!("&{}", place(p))),
                        Actual::Reborrow(id) => Ok(format!("&*x{}", id)),
                    })
                    .collect::<Result<Vec<_>>>()?;
                if tail == Some(name.as_str()) {
                    format!("{{ next = {}; continue 'recur }}", tuple(&args))
                } else {
                    self.call(&self.item(name, types)?, args)
                }
            }
            ExprNode::Function(name, types) => {
                let tmp = self.temp();
                let item = self.item(name, types)?;
                let value = if self.closures {
                    format!("std::rc::Rc::new({item})")
                } else {
                    item
                };
                format!("{{ let {tmp}: {} = {value}; {tmp} }}", self.ty(&e.ty)?)
            }
            ExprNode::Closure(name, saved) => {
                let (arity, once) = match &e.ty {
                    Type::Fn(params, _) => (params.len(), false),
                    Type::Cont(_, _) => (1, true),
                    _ => return Err(invalid("closure needs a function or continuation type")),
                };
                let mut bindings = String::new();
                let mut passed = Vec::new();
                for (i, cell) in saved.iter().enumerate() {
                    write!(bindings, "let c{i} = {}; ", self.expr(cell)?).unwrap();
                    passed.push(if once {
                        format!("c{i}")
                    } else {
                        format!("c{i}.clone()")
                    });
                }
                let formals = (0..arity).map(|i| format!("a{i}")).collect::<Vec<_>>();
                passed.extend(formals.iter().cloned());
                let args = self.with_host(passed, "host");
                let formals = self.with_host(formals, "host");
                let tmp = self.temp();
                let ty = self.ty(&e.ty)?;
                let target = self.item(name, &[])?;
                let body = format!("move |{formals}| {target}({args})");
                let value = if once {
                    format!("Continuation::new({body}, host)?")
                } else {
                    format!("std::rc::Rc::new({body})")
                };
                format!("{{ {bindings}let {tmp}: {ty} = {value}; {tmp} }}")
            }
            ExprNode::Invoke(f, xs) => {
                let mut callee = format!("({})", self.expr(f)?);
                if matches!(f.ty, Type::Cont(..)) {
                    callee.push_str(".resume");
                }
                let args = self.exprs(xs)?;
                self.call(&callee, args)
            }
            ExprNode::Match(subject, arms) => self.match_expr(subject, arms)?,
        })
    }

    fn match_expr(&mut self, subject: &Scrutinee, arms: &[Arm]) -> Result<String> {
        let tmp = self.temp();
        let (ty, value, shared) = match subject {
            Scrutinee::Outcome(value) => {
                let [ok, err] = arms else {
                    return Err(invalid("invalid result arms"));
                };
                return Ok(format!(
                    "match {} {{ Ok(x{}) => {{ {} }}, Err(x{}) => {{ {} }} }}",
                    self.expr(value)?,
                    ok.binders[0],
                    self.expr(&ok.expr)?,
                    err.binders[0],
                    self.expr(&err.expr)?
                ));
            }
            Scrutinee::Owned(e) => ("Dat", self.expr(e)?, false),
            Scrutinee::Shared(id) => ("&Dat", format!("&*x{}", id), true),
        };
        let mut code = format!("{{ let {}: {} = {}; match {} {{\n", tmp, ty, value, tmp);
        for (tag, arm) in arms.iter().enumerate() {
            let (pattern, locals) = match (tag, arm.binders.as_slice()) {
                (0, []) => ("Dat::Nil".into(), String::new()),
                (1..=3, [id]) => {
                    let tag_name = ["Bool", "Num", "Sym"][tag - 1];
                    if shared {
                        let payload = self.temp();
                        (
                            format!("Dat::{}({})", tag_name, payload),
                            format!("let x{} = *{}; ", id, payload),
                        )
                    } else {
                        (format!("Dat::{}(x{})", tag_name, id), String::new())
                    }
                }
                (4, [h, t]) => {
                    let (a, b) = (self.temp(), self.temp());
                    let unpack = if shared {
                        format!(
                            "let x{}: &Dat = {}.as_ref(); let x{}: &Dat = {}.as_ref(); ",
                            h, a, t, b
                        )
                    } else {
                        format!("let x{}: Dat = *{}; let x{}: Dat = *{}; ", h, a, t, b)
                    };
                    (format!("Dat::Cons({}, {})", a, b), unpack)
                }
                _ => return Err(invalid("malformed datum arm")),
            };
            writeln!(
                code,
                "    {} => {{ {}{} }},",
                pattern,
                locals,
                self.expr(&arm.expr)?
            )
            .unwrap();
        }
        code.push_str("} }");
        Ok(code)
    }

    fn stmt(&mut self, s: &Stmt, block: Option<&str>) -> Result<String> {
        Ok(match s {
            Stmt::BindOk(id, e) => {
                let block = block.ok_or_else(|| invalid("let-ok needs a block"))?;
                format!(
                    "let x{id} = match {} {{ Ok(v) => v, Err(msg) => break '{block} Err(msg) }};",
                    self.expr(e)?
                )
            }
            Stmt::Bind(id, m, ty, e) => format!(
                "let {}x{}: {} = {};",
                if *m { "mut " } else { "" },
                id,
                self.ty(ty)?,
                self.expr(e)?
            ),
            Stmt::Borrow {
                id,
                unique,
                input,
                via,
                ..
            } => {
                let borrow = format!("&{}{}", if *unique { "mut " } else { "" }, place(input));
                let value = match via {
                    Some(name) => format!("v{}({})", self.views[name.as_str()], borrow),
                    None => borrow,
                };
                format!("let x{} = {};", id, value)
            }
            Stmt::Assign(p, e) => format!("{} = {};", place(p), self.expr(e)?),
            Stmt::Replace(p, e) => self.put(&place(p), e)?,
            Stmt::Write(id, e) => self.put(&format!("*x{}", id), e)?,
            Stmt::Touch(id) => format!("seen(&*x{});", id),
            Stmt::Drop(e) => format!("std::mem::drop({});", self.expr(e)?),
        })
    }

    fn put(&mut self, destination: &str, value: &Expr) -> Result<String> {
        let rhs = self.temp();
        Ok(format!(
            "{{ let {} = {}; put(&mut {}, {}); }}",
            rhs,
            self.expr(value)?,
            destination,
            rhs
        ))
    }

    fn view(&mut self, name: &str, v: &View) -> Result<String> {
        let id = self.views[name];
        let mode = if v.unique { "mut " } else { "" };
        let mut out = format!(
            "\nfn v{id}<'p{id}>(p: &'p{id} {mode}{}) -> &'p{id} {mode}{} {{\n",
            self.ty(&v.input)?,
            self.ty(&v.output)?
        );
        for (i, (mutable, ty, init)) in v.locals.iter().enumerate() {
            writeln!(
                out,
                "    let {}k{}: {} = {};",
                if *mutable { "mut " } else { "" },
                i,
                self.ty(ty)?,
                self.expr(init)?
            )
            .unwrap();
        }
        write!(out, "    &{mode}(*p)").unwrap();
        for i in &v.path {
            write!(out, ".{i}").unwrap();
        }
        out.push_str("\n}\n");
        Ok(out)
    }

    fn module(&mut self, m: &'a Ready) -> Result<String> {
        let mut source = PRELUDE.to_owned();
        if m.uses_numeric_extension() {
            append_numbers(&mut source);
        }
        use risp_kernel::ScriptLibrary::{Binary, Regex, Services};
        if m.uses_formats() || m.uses_script_library(Services) {
            append_formats(&mut source);
        }
        for library in [Binary, Regex, Services] {
            if m.uses_script_library(library) {
                append_library(&mut source, library);
            }
        }
        if self.host_io {
            source.push_str("\nmod path_glob {\n");
            source.push_str(include_str!("../../kernel/src/path_glob.rs"));
            source.push_str("\n}\n");
            source.push_str("\nmod process_pipeline {\n");
            source.push_str(include_str!("../../kernel/src/process_pipeline.rs"));
            source.push_str("\n}\n");
            source.push_str("\nmod everyday_io {\n");
            source.push_str(include_str!("../../kernel/src/everyday_io.rs"));
            source.push_str("\n}\n");
            source.push_str("\nmod risp_host {\n");
            source.push_str(HOST_IO);
            source.push_str("\n}\nuse risp_host::HostIo;\n");
            source.push_str(include_str!("io.in"));
            if self.continuations {
                source.push_str(if m.effect_operations().is_empty() {
                    include_str!("control-run.in")
                } else if m.uses_deferred_resumption() {
                    include_str!("deep-run.in")
                } else {
                    include_str!("handler-run.in")
                });
                source.push_str(include_str!("continuation.in"));
            }
        }
        for (name, view) in m.views() {
            source.push_str(&self.view(name, view)?);
        }
        for (name, f) in m.functions() {
            source.push_str(&self.function(name, f)?);
        }
        if self.continuations && !m.effect_operations().is_empty() {
            self.handler_frame(m, &mut source)?;
        }
        if self.record_streams {
            source.push_str("\nmod record_stream {\n");
            source.push_str(include_str!("../../kernel/src/record_stream.rs"));
            source.push_str("\n}\n");
        }
        self.generics = &[];
        Ok(source)
    }
}

fn append_numbers(source: &mut String) {
    source.push_str("\nmod numbers {\n");
    source.push_str(include_str!("../../kernel/src/numbers.rs"));
    source.push_str("\n}\n");
}

fn append_library(source: &mut String, library: risp_kernel::ScriptLibrary) {
    let (module, code) = match library {
        risp_kernel::ScriptLibrary::Binary => {
            ("binary", include_str!("../../kernel/src/binary.rs"))
        }
        risp_kernel::ScriptLibrary::Regex => {
            ("text_regex", include_str!("../../kernel/src/text_regex.rs"))
        }
        risp_kernel::ScriptLibrary::Services => (
            "service_codec",
            include_str!("../../kernel/src/service_codec.rs"),
        ),
    };
    writeln!(source, "\nmod {module} {{\n{code}\n}}").unwrap();
}

fn append_formats(source: &mut String) {
    source.push_str("\nmod formats {\n");
    source.push_str(include_str!("../../kernel/src/formats.rs"));
    source.push_str("\n}\n");
}

/// Emit all residual definitions. The output can be compiled as a private Rust library.
pub fn emit_module(m: &Ready) -> Result<String> {
    Emitter::new(m).module(m)
}

fn host_return_support(m: &Ready, type_args: &[Type]) -> String {
    let mut text = HOST.to_owned();
    if m.uses_numeric_extension() || type_args.iter().any(Type::contains_numeric_extension) {
        text.push_str(include_str!("numeric-host.in"));
    }
    if m.uses_collections() || type_args.iter().any(Type::contains_collection) {
        text.push_str(include_str!("collection-host.in"));
    }
    if m.uses_formats() || type_args.iter().any(Type::contains_json) {
        text.push_str(include_str!("json-host.in"));
    }
    text
}

fn append_process_host(source: &mut String, m: &Ready, entry: &str) {
    source.push_str(include_str!("process.in"));
    if m.host_effects(entry)
        .is_some_and(|row| !row.contains(&risp_kernel::HostEffect::RunPipeline))
    {
        source.push_str("    host.allow_stdin_read_ahead();\n");
    }
}

/// Emit a standalone executable with a typed wrapper for a single public call.
pub fn emit_call(m: &Ready, name: &str, ts: &[Type], args: &[Value]) -> Result<String> {
    let result_type = m.validate_call(name, ts, args)?;
    let mut emitter = Emitter::new(m);
    let mut source = emitter.module(m)?;
    if !m.uses_numeric_extension() && ts.iter().any(Type::contains_numeric_extension) {
        append_numbers(&mut source);
    }
    if !m.uses_formats()
        && !m.uses_script_library(risp_kernel::ScriptLibrary::Services)
        && ts.iter().any(Type::contains_json)
    {
        append_formats(&mut source);
    }
    source.push_str(&host_return_support(m, ts));
    if result_type.contains_outcome() {
        source.push_str(include_str!("result-host.in"));
    }
    source.push_str("\nfn run() -> std::io::Result<()> {\n");
    if emitter.host_io {
        append_process_host(&mut source, m, name);
        emitter.start_control(&mut source);
    }
    let mut actuals = Vec::new();
    for (i, (arg, param)) in args
        .iter()
        .zip(&m.functions()[name].signature.params)
        .enumerate()
    {
        writeln!(source, "    let h{} = {};", i, constant(arg)?).unwrap();
        let borrow = if param.mode == Mode::Shared { "&" } else { "" };
        actuals.push(format!("{}h{}", borrow, i));
    }
    let call = emitter.call(&emitter.item(name, ts)?, actuals);
    if m.suppresses_unit_return(name, ts) {
        writeln!(source, "    {call};\n    Ok(())\n}}").unwrap();
    } else {
        writeln!(source, "    write_return({call})\n}}").unwrap();
    }
    source.push_str(MAIN);
    Ok(source)
}

const MAIN: &str = r#"
fn main() {
    if let Err(error) = run() {
        use std::io::Write;
        let mut line = error.to_string().into_bytes();
        line.push(b'\n');
        let mut err = std::io::stderr().lock();
        let _ = err.write_all(&line).and_then(|()| err.flush());
        std::process::exit(1);
    }
}
"#;

mod script;
pub use script::{emit_restricted_script, emit_script, script_arguments, SourceSite};

mod comparison;
mod format_ops;
pub use comparison::comparison_image;
