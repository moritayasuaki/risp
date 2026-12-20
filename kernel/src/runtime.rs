//! Explicit continuation and operand stacks keep Risp recursion off the Rust stack.
//! Runtime work consumes a shared counter. Replay instead decrements at each
//! charged parent and passes the same remaining height to all of its children.
use crate::*;
use std::collections::BTreeMap;
use std::mem;
mod list_walk;
use list_walk::ListWalk;
fn interface(msg: &str) -> Error {
    err(Kind::InterfaceError, 0, msg)
}
fn fault(msg: &str) -> Error {
    err(Kind::RuntimeFault, 0, msg)
}
fn valid_datum(d: &Datum) -> bool {
    let mut todo = vec![d];
    while let Some(d) = todo.pop() {
        match d {
            Datum::Sym(s) if !identifier(s) => return false,
            Datum::Cons(h, t) => {
                todo.push(t);
                todo.push(h)
            }
            _ => {}
        }
    }
    true
}
fn valid(v: &Value, t: &Type) -> bool {
    match (v, t) {
        (Value::Unit, Type::Unit) | (Value::Bool(_), Type::Bool) | (Value::U32(_), Type::U32) => {
            true
        }
        (Value::I64(_), Type::I64) | (Value::F64(_), Type::F64) | (Value::Date(_), Type::Date) => {
            true
        }
        (Value::String(_), Type::String)
        | (Value::Json(_), Type::Json)
        | (Value::Bytes(_), Type::Bytes) => true,
        (Value::Symbol(s), Type::Symbol) => identifier(s),
        (Value::Datum(d), Type::Datum) => valid_datum(d),
        (Value::Success(v), Type::Outcome(t)) => valid(v, t),
        (Value::Failure(_), Type::Outcome(_)) => true,
        (Value::List(xs), Type::List(t)) => xs.iter().all(|x| valid(x, t)),
        (Value::Map(xs), Type::Map(t)) => xs.values().all(|x| valid(x, t)),
        (Value::Pair(l, r), Type::Pair(a, b)) => valid(l, a) && valid(r, b),
        _ => false,
    }
}
impl Ready {
    pub fn validate_call(&self, n: &str, types: &[Type], args: &[Value]) -> Result<Type> {
        if !self.public.iter().any(|s| s == n) {
            return Err(interface("unknown public function"));
        }
        let s = &self.functions[n].signature;
        if s.generics.len() != types.len() || s.params.len() != args.len() {
            return Err(interface("wrong host call arity"));
        }
        for ((_, bounded), k) in s.generics.iter().zip(types) {
            if !k.ground() || k.contains_continuation() || (*bounded && !k.copyable(&[])) {
                return Err(interface("invalid ground type argument or Copy bound"));
            }
        }
        let r = s.result.substitute(&s.generics, types);
        if !r.portable() {
            return Err(interface("nonportable result"));
        }
        for (p, v) in s.params.iter().zip(args) {
            if p.ty.contains_continuation() || !valid(v, &p.ty.substitute(&s.generics, types)) {
                return Err(interface("invalid host argument"));
            }
        }
        self.check_entry_effects(n)?;
        Ok(r)
    }
    pub fn invoke(&self, n: &str, types: &[Type], args: Vec<Value>) -> Result<Value> {
        self.invoke_with_host(n, types, args, None, &mut ProcessHost::default())
    }
    pub fn invoke_bounded(
        &self,
        n: &str,
        types: &[Type],
        args: Vec<Value>,
        steps: usize,
    ) -> Result<Value> {
        self.invoke_with_host(n, types, args, Some(steps), &mut ProcessHost::default())
    }
    pub fn invoke_with_host(
        &self,
        n: &str,
        types: &[Type],
        args: Vec<Value>,
        steps: Option<usize>,
        host: &mut dyn HostIo,
    ) -> Result<Value> {
        self.start(n, types, args, steps, None, None, host)
    }
    pub fn invoke_traced(
        &self,
        n: &str,
        types: &[Type],
        args: Vec<Value>,
        steps: usize,
        trace: &mut Vec<TraceEvent>,
    ) -> Result<Value> {
        self.invoke_traced_with_host(n, types, args, steps, trace, &mut ProcessHost::default())
    }
    pub fn invoke_traced_with_host(
        &self,
        n: &str,
        types: &[Type],
        args: Vec<Value>,
        steps: usize,
        trace: &mut Vec<TraceEvent>,
        host: &mut dyn HostIo,
    ) -> Result<Value> {
        self.start(n, types, args, Some(steps), None, Some(trace), host)
    }
    pub fn replay_word(&self, n: &str, input: u32, k: u32) -> Result<u32> {
        let eligible = self.functions.get(n).map_or(false, |f| {
            let s = &f.signature;
            self.public.iter().any(|x| x == n)
                && s.generics.is_empty()
                && s.result == Type::U32
                && matches!(&s.params[..],[p] if p.mode!=Mode::Shared && p.ty==Type::U32)
        });
        if !eligible || self.may_perform_io(n) {
            return Err(err(Kind::StaticError, 0, "ineligible replay target"));
        }
        match self.start(
            n,
            &[],
            vec![Value::U32(input)],
            Some(10_000_000),
            Some(k),
            None,
            &mut ProcessHost::default(),
        )? {
            Value::U32(v) => Ok(v),
            _ => Err(fault("replay produced non-word")),
        }
    }
    fn start(
        &self,
        n: &str,
        types: &[Type],
        args: Vec<Value>,
        steps: Option<usize>,
        height: Height,
        trace: Option<&mut Vec<TraceEvent>>,
        host: &mut dyn HostIo,
    ) -> Result<Value> {
        self.validate_call(n, types, &args)?;
        let mut vm = Machine::new(self, steps, height.is_some(), trace, host);
        let children = descend(height)?;
        let sig = &self.functions[n].signature;
        for (p, v) in sig.params.iter().zip(args) {
            descend(children)?;
            let a = vm.alloc(v);
            vm.frame().owners.push(a.root);
            let arg = if p.mode == Mode::Shared {
                Arg::Shared(a)
            } else {
                let slot = vm.place_mut(&a)?;
                Arg::Val(if p.ty.substitute(&sig.generics, types).copyable(&[]) {
                    slot.clone()
                } else {
                    mem::replace(slot, Value::Moved)
                })
            };
            vm.operands.push(arg)
        }
        vm.tasks.push(Task::Exit(0)); // synthetic caller and driver cleanup
        vm.call(n, children)?;
        vm.run()
    }
}
type Height = Option<u32>;
fn descend(h: Height) -> Result<Height> {
    match h {
        Some(0) => Err(err(
            Kind::StaticError,
            0,
            "by-run exhausted written derivation height",
        )),
        Some(k) => Ok(Some(k - 1)),
        None => Ok(None),
    }
}
#[derive(Clone)]
struct Address {
    root: usize,
    fields: Vec<usize>,
    children: Vec<usize>,
}
enum Arg {
    Val(Value),
    Shared(Address),
}
#[derive(Default)]
struct Frame {
    activation: usize,
    label: String,
    bindings: BTreeMap<Id, Address>,
    owners: Vec<usize>,
}
fn pair(a: Value, b: Value) -> Value {
    Value::Pair(Box::new(a), Box::new(b))
}
fn finish<T: Default>(
    op: &str,
    offset: usize,
    value: std::io::Result<T>,
    encode: impl FnOnce(T) -> Value,
) -> Result<Value> {
    if op.starts_with("try-") {
        let (ok, (value, message)) = host_io::outcome(value);
        Ok(pair(
            Value::Bool(ok),
            pair(encode(value), Value::String(message)),
        ))
    } else {
        value
            .map(encode)
            .map_err(|e| err(Kind::HostError, offset, format!("{op}: {e}")))
    }
}

struct Stream<'a> {
    records: record_stream::Records,
    format: RecordFormat,
    callback: Value,
    op: &'a str,
    offset: usize,
    height: Height,
}

impl Stream<'_> {
    fn next(&mut self) -> std::io::Result<Option<Value>> {
        match self.format {
            RecordFormat::Csv => self
                .records
                .csv()
                .map(|row| row.map(|ss| Value::List(ss.into_iter().map(Value::String).collect()))),
            RecordFormat::Array => self.records.array().map(|v| v.map(Value::Json)),
            RecordFormat::Ndjson => self.records.ndjson().map(|v| v.map(Value::Json)),
        }
    }
}
// A whole group has one dynamic extent. Clauses execute outside that extent.
#[derive(Default)]
struct Handler<'a> {
    clauses: BTreeMap<&'a str, Value>,
    after: Vec<Value>,
}
// Reserved internal label. The perform site's pending tasks are already the
// continuation of the operation, so tail resume just delivers its operand.
const RESUME_OPERATION: &str = "@resume-operation";

enum Task<'a> {
    Expr(&'a Expr, Height),
    Stmt(&'a Stmt, usize, Height, usize),
    BindOk(Id, usize),
    Actual(&'a Actual, Height),
    View(&'a View, usize, Height),
    Primitive(&'a str, usize, usize),
    Handle(&'a str, &'a Expr, Height),
    LeaveHandler(Height),
    Defer,
    AfterAnswer(Vec<Value>, Height),
    Perform(&'a str, usize, usize, Height),
    RestoreHandlers,
    InspectCollection(&'a Place, usize, Height),
    Choose(&'a Expr, &'a Expr, Height),
    Call(&'a str, Height),
    Invoke(usize, Height),
    Close(&'a str, usize, bool),
    StartList(ListOp, Height),
    AfterList(Box<ListWalk>, Option<Value>, Height),
    StartLoop(Id, &'a Expr, Height),
    OpenStream(RecordFormat, &'a str, usize, Height),
    ReadStream(Stream<'a>),
    AfterRecord(Stream<'a>),
    Loop(std::vec::IntoIter<Value>, Id, &'a Expr, Height),
    OwnedMatch(&'a [Arm], Height),
    Bind(Id),
    BindBorrow(Id, Address, usize),
    Set(Address, bool, usize),
    Drop,
    Exit(usize),
    Return,
    Clean(Vec<Value>, Option<(Address, usize)>),
}
struct Machine<'a, 't, 'h> {
    host: &'h mut dyn HostIo,
    trace: Option<&'t mut Vec<TraceEvent>>,
    activations: usize,
    next_continuation: u64,
    handlers: Vec<Handler<'a>>,
    suspended: Vec<Vec<Handler<'a>>>,
    module: &'a Ready,
    frames: Vec<Frame>,
    store: BTreeMap<usize, Value>,
    next: usize,
    tasks: Vec<Task<'a>>,
    operands: Vec<Arg>,
    steps: Option<usize>,
    proof: bool,
}
impl<'a, 't, 'h> Machine<'a, 't, 'h> {
    fn new(
        module: &'a Ready,
        steps: Option<usize>,
        proof: bool,
        trace: Option<&'t mut Vec<TraceEvent>>,
        host: &'h mut dyn HostIo,
    ) -> Self {
        Self {
            module,
            trace,
            host,
            activations: 0,
            next_continuation: 0,
            handlers: Vec::new(),
            suspended: Vec::new(),
            frames: vec![Frame::default()],
            store: BTreeMap::new(),
            next: 0,
            tasks: vec![],
            operands: vec![],
            steps,
            proof,
        }
    }
    fn record(
        &mut self,
        a: &Address,
        at: usize,
        operation: &'static str,
        retired_tag: Option<&'static str>,
    ) -> Result<()> {
        if self.trace.is_some() {
            let f = self.frames.last().unwrap();
            let referent_tag = if a.children.is_empty() {
                tag(self.referent(a)?)
            } else {
                datum_tag(self.datum(a)?)
            };
            let event = TraceEvent {
                activation: f.activation,
                function: f.label.clone(),
                offset: at,
                root: a.root,
                fields: a.fields.clone(),
                children: a.children.clone(),
                operation,
                referent_tag,
                retired_tag,
            };
            if let Some(trace) = &mut self.trace {
                trace.push(event);
            }
        }
        Ok(())
    }
    fn frame(&mut self) -> &mut Frame {
        self.frames.last_mut().expect("active frame")
    }
    fn alloc(&mut self, v: Value) -> Address {
        let root = self.next;
        self.next += 1;
        self.store.insert(root, v);
        Address {
            root,
            fields: vec![],
            children: vec![],
        }
    }
    fn bind(&mut self, id: Id, v: Arg) {
        let a = match v {
            Arg::Shared(a) => a,
            Arg::Val(v) => {
                let a = self.alloc(v);
                self.frame().owners.push(a.root);
                a
            }
        };
        self.frame().bindings.insert(id, a);
    }
    fn addr(&self, id: Id) -> Result<Address> {
        self.frames
            .last()
            .and_then(|f| f.bindings.get(&id))
            .cloned()
            .ok_or_else(|| fault("unknown runtime binding"))
    }
    fn place(&self, p: &Place) -> Result<Address> {
        let mut a = self.addr(p.root)?;
        a.fields.extend_from_slice(&p.fields);
        Ok(a)
    }
    fn place_mut(&mut self, a: &Address) -> Result<&mut Value> {
        if !a.children.is_empty() {
            return Err(fault("write through borrowed datum child"));
        }
        let mut p = self
            .store
            .get_mut(&a.root)
            .ok_or_else(|| fault("dead runtime root"))?;
        for &i in &a.fields {
            match p {
                Value::Pair(l, r) => p = if i == 0 { l } else { r },
                _ => return Err(fault("invalid pair projection")),
            }
        }
        Ok(p)
    }
    fn referent(&self, a: &Address) -> Result<&Value> {
        let mut v = self
            .store
            .get(&a.root)
            .ok_or_else(|| fault("dead runtime root"))?;
        for &i in &a.fields {
            match v {
                Value::Pair(l, r) => v = if i == 0 { l } else { r },
                _ => return Err(fault("invalid pair projection")),
            }
        }
        Ok(v)
    }
    fn datum(&self, a: &Address) -> Result<&Datum> {
        let mut d = match self.referent(a)? {
            Value::Datum(d) => d,
            _ => return Err(fault("expected borrowed datum")),
        };
        for &i in &a.children {
            match d {
                Datum::Cons(h, t) => d = if i == 0 { h } else { t },
                _ => return Err(fault("invalid datum selector")),
            }
        }
        Ok(d)
    }
    fn value(&mut self) -> Result<Value> {
        match self.operands.pop() {
            Some(Arg::Val(v)) => Ok(v),
            _ => Err(fault("missing value operand")),
        }
    }
    fn put(&mut self, v: Value) {
        self.operands.push(Arg::Val(v))
    }
    fn call(&mut self, n: &str, h: Height) -> Result<()> {
        let f = self
            .module
            .functions
            .get(n)
            .ok_or_else(|| fault("invalid code label"))?;
        let at = self
            .operands
            .len()
            .checked_sub(f.signature.params.len())
            .ok_or_else(|| fault("insufficient arguments"))?;
        let args = self.operands.split_off(at);
        self.activations += 1;
        self.frames.push(Frame {
            activation: self.activations,
            label: n.into(),
            ..Frame::default()
        });
        for (p, v) in f.signature.params.iter().zip(args) {
            self.bind(p.id, v)
        }
        self.tasks.push(Task::Return);
        self.tasks.push(Task::Exit(0));
        self.tasks.push(Task::Expr(&f.body, h));
        Ok(())
    }
    fn continuation(&mut self, name: &str, saved: Vec<Value>) -> Result<()> {
        let id = self.next_continuation;
        self.next_continuation = id
            .checked_add(1)
            .ok_or_else(|| fault("continuation identifier exhausted"))?;
        self.host.control_event(ControlEvent::Create(id));
        self.put(Value::Continuation(id, name.to_owned(), saved));
        Ok(())
    }
    fn perform(&mut self, op: &str, count: usize, offset: usize, h: Height) -> Result<()> {
        let (index, clause) = self
            .handlers
            .iter()
            .enumerate()
            .rev()
            .find_map(|(i, group)| group.clauses.get(op).map(|clause| (i, clause.clone())))
            .ok_or_else(|| {
                err(
                    Kind::RuntimeFault,
                    offset,
                    format!("unhandled operation {op}"),
                )
            })?;
        let at = self
            .operands
            .len()
            .checked_sub(count)
            .ok_or_else(|| fault("missing operation argument"))?;
        // The clause can itself perform, including forwarding this operation
        // to an outer group. Resume reinstalls all suspended inner groups.
        self.suspended.push(self.handlers.split_off(index));
        self.tasks.push(Task::RestoreHandlers);
        self.operands.insert(at, Arg::Val(clause));
        self.continuation(RESUME_OPERATION, vec![])?;
        self.tasks.push(Task::Invoke(count + 1, h));
        Ok(())
    }
    fn operands(
        &mut self,
        op: &'a str,
        mut vs: &'a [Expr],
        offset: usize,
        h: Height,
    ) -> Result<()> {
        if let Some(names) = op.strip_prefix("@handle:") {
            let (body, clauses) = vs
                .split_last()
                .ok_or_else(|| fault("missing handled body"))?;
            self.tasks.push(Task::Handle(names, body, h));
            vs = clauses;
        } else if let Some(name) = op.strip_prefix("@perform:") {
            self.tasks.push(Task::Perform(name, vs.len(), offset, h));
        } else if op == "@after" {
            self.tasks.push(Task::Defer);
        } else if let Some(operation) = ListOp::from_name(op) {
            self.tasks.push(Task::StartList(operation, h));
        } else if let Some(format) = RecordFormat::operation(op) {
            self.tasks.push(Task::OpenStream(format, op, offset, h));
        } else {
            self.tasks.push(Task::Primitive(op, vs.len(), offset));
        }
        if let Some(place) = script::collection_read(op, vs) {
            for v in vs[1..].iter().rev() {
                self.tasks.push(Task::Expr(v, h));
            }
            self.tasks
                .push(Task::InspectCollection(place, vs[0].offset, h));
        } else {
            for v in vs.iter().rev() {
                self.tasks.push(Task::Expr(v, h));
            }
        }
        Ok(())
    }
    fn effect(&mut self, op: &str, args: &[Arg], offset: usize) -> Result<Value> {
        if self.proof {
            return Err(err(
                Kind::StaticError,
                offset,
                "host I/O during proof replay",
            ));
        }
        fn strings(xs: Vec<String>) -> Value {
            Value::List(xs.into_iter().map(Value::String).collect())
        }
        fn words(xs: Vec<u32>) -> Value {
            Value::List(xs.into_iter().map(Value::U32).collect())
        }
        fn argv(xs: &[Value]) -> Result<Vec<String>> {
            xs.iter()
                .map(|x| match x {
                    Value::String(s) => Ok(s.clone()),
                    _ => Err(fault("process argument is not a string")),
                })
                .collect()
        }
        fn commands(xs: &[Value]) -> Result<Vec<Vec<String>>> {
            xs.iter()
                .map(|x| match x {
                    Value::List(v) => argv(v),
                    _ => Err(fault("pipeline command is not an argument list")),
                })
                .collect()
        }
        fn optional(s: Option<String>) -> Value {
            pair(
                Value::Bool(s.is_some()),
                Value::String(s.unwrap_or_default()),
            )
        }
        fn process_result((code, (stdout, stderr)): (u32, (String, String))) -> Value {
            pair(
                Value::U32(code),
                pair(Value::String(stdout), Value::String(stderr)),
            )
        }
        self.host.set_request_site(offset);
        match (op.strip_prefix("try-").unwrap_or(op), args) {
            ("print", [Arg::Val(Value::String(s))]) => {
                finish(op, offset, self.host.print(s), |()| Value::Unit)
            }
            ("eprint", [Arg::Val(Value::String(s))]) => {
                finish(op, offset, self.host.eprint(s), |()| Value::Unit)
            }
            ("read-file-bytes", [Arg::Val(Value::String(p))]) => {
                finish(op, offset, self.host.read_file_bytes(p), Value::Bytes)
            }
            ("write-file-bytes", [Arg::Val(Value::String(p)), Arg::Val(Value::Bytes(b))]) => {
                finish(op, offset, self.host.write_file_bytes(p, b), |()| {
                    Value::Unit
                })
            }
            ("read-stdin-bytes", [Arg::Val(Value::U32(n))]) => {
                finish(op, offset, self.host.read_stdin_bytes(n), Value::Bytes)
            }
            ("write-stdout-bytes", [Arg::Val(Value::Bytes(b))]) => {
                finish(op, offset, self.host.write_stdout_bytes(b), |()| {
                    Value::Unit
                })
            }
            ("write-stderr-bytes", [Arg::Val(Value::Bytes(b))]) => {
                finish(op, offset, self.host.write_stderr_bytes(b), |()| {
                    Value::Unit
                })
            }
            (
                "run-pipeline",
                [Arg::Val(Value::List(xs)), Arg::Val(Value::String(input)), Arg::Val(Value::String(output))],
            ) => finish(
                op,
                offset,
                self.host.run_pipeline(&commands(xs)?, input, output),
                words,
            ),
            ("pipeline-bytes", [Arg::Val(Value::List(xs)), Arg::Val(Value::Bytes(b))]) => finish(
                op,
                offset,
                self.host.pipeline_bytes(&commands(xs)?, b),
                |(codes, b)| pair(words(codes), Value::Bytes(b)),
            ),
            ("read-line", []) => finish(op, offset, self.host.read_line(), Value::String),
            ("replace-copy", [Arg::Val(Value::String(src)), Arg::Val(Value::String(dst))]) => {
                finish(op, offset, self.host.replace_copy(src, dst), |()| {
                    Value::Unit
                })
            }
            ("file-info", [Arg::Val(Value::String(path))]) => finish(
                op,
                offset,
                self.host.file_info(path),
                |(kind, (size, modified))| {
                    pair(
                        Value::String(kind),
                        pair(Value::I64(size), Value::I64(modified)),
                    )
                },
            ),
            ("unix-time", []) => finish(op, offset, self.host.unix_time(), Value::I64),
            ("path-within", [Arg::Val(Value::String(path)), Arg::Val(Value::String(root))]) => {
                finish(op, offset, self.host.path_within(path, root), Value::Bool)
            }
            ("sleep-ms", [Arg::Val(Value::U32(ms))]) => {
                finish(op, offset, self.host.sleep_ms(ms), |()| Value::Unit)
            }
            ("append-file", [Arg::Val(Value::String(path)), Arg::Val(Value::String(text))]) => {
                finish(op, offset, self.host.append_file(path, text), |()| {
                    Value::Unit
                })
            }
            ("temp-file", []) => finish(op, offset, self.host.temp_file(), Value::String),
            (
                "run-process-with",
                [Arg::Val(Value::String(program)), Arg::Val(Value::List(args)), Arg::Val(Value::String(cwd)), Arg::Val(Value::Map(vars)), Arg::Val(Value::U32(ms))],
            ) => {
                let vars = vars
                    .iter()
                    .map(|(key, value)| match value {
                        Value::String(s) => Ok((key.clone(), s.clone())),
                        _ => Err(fault("environment value is not a string")),
                    })
                    .collect::<Result<BTreeMap<_, _>>>()?;
                finish(
                    op,
                    offset,
                    self.host
                        .run_process_with(program, &argv(args)?, cwd, &vars, ms),
                    process_result,
                )
            }
            ("next-line", []) => finish(op, offset, self.host.next_line(), optional),
            ("read-file", [Arg::Val(Value::String(p))]) => {
                finish(op, offset, self.host.read_file(p), Value::String)
            }
            ("write-file", [Arg::Val(Value::String(p)), Arg::Val(Value::String(s))]) => {
                finish(op, offset, self.host.write_file(p, s), |()| Value::Unit)
            }
            ("signal-pending", []) => finish(op, offset, self.host.signal_pending(), Value::Bool),
            ("list-dir", [Arg::Val(Value::String(p))]) => {
                finish(op, offset, self.host.list_dir(p), strings)
            }
            ("copy-file", [Arg::Val(Value::String(src)), Arg::Val(Value::String(dst))]) => {
                finish(op, offset, self.host.copy_file(src, dst), |()| Value::Unit)
            }
            ("rename-path", [Arg::Val(Value::String(src)), Arg::Val(Value::String(dst))]) => {
                finish(op, offset, self.host.rename_path(src, dst), |()| {
                    Value::Unit
                })
            }
            ("remove-file", [Arg::Val(Value::String(p))]) => {
                finish(op, offset, self.host.remove_file(p), |()| Value::Unit)
            }
            ("make-dir", [Arg::Val(Value::String(p))]) => {
                finish(op, offset, self.host.make_dir(p), |()| Value::Unit)
            }
            ("remove-dir", [Arg::Val(Value::String(p))]) => {
                finish(op, offset, self.host.remove_dir(p), |()| Value::Unit)
            }
            ("glob", [Arg::Val(Value::String(base)), Arg::Val(Value::String(pattern))]) => {
                finish(op, offset, self.host.glob(base, pattern), strings)
            }
            ("env-get", [Arg::Val(Value::String(n))]) => {
                finish(op, offset, self.host.env_get(n), optional)
            }
            (kind @ ("http-transport" | "sqlite-transport"), [Arg::Val(Value::List(xs))]) => {
                let args = argv(xs)?;
                let result = if kind == "http-transport" {
                    self.host.http_transport(&args)
                } else {
                    self.host.sqlite_transport(&args, crate::SQLITE_REQUEST)
                };
                finish(op, offset, result, process_result)
            }
            ("run-process", [Arg::Val(Value::String(name)), Arg::Val(Value::List(xs))]) => {
                let argv = argv(xs)?;
                finish(
                    op,
                    offset,
                    self.host.run_process(name, &argv),
                    process_result,
                )
            }
            _ => Err(fault("invalid host primitive operands")),
        }
    }
    fn tag(&mut self, arms: &'a [Arm], index: usize, args: Vec<Arg>, h: Height) {
        let arm = &arms[index];
        let start = self.frame().owners.len();
        for (id, v) in arm.binders.iter().zip(args) {
            self.bind(*id, v)
        }
        self.tasks.push(Task::Exit(start));
        self.tasks.push(Task::Expr(&arm.expr, h))
    }
    fn run(&mut self) -> Result<Value> {
        while let Some(action) = self.tasks.pop() {
            if let Some(k) = &mut self.steps {
                if *k == 0 {
                    return Err(err(
                        Kind::Limit,
                        0,
                        if self.proof {
                            "Limit(proof)"
                        } else {
                            "Limit(runtime)"
                        },
                    ));
                }
                *k -= 1
            }
            match action {
                Task::Expr(e, height) => {
                    let h = descend(height)?;
                    match &e.node {
                        ExprNode::Literal(v) => self.put(v.clone()),
                        ExprNode::Function(n, _) => self.put(Value::Function(n.clone())),
                        ExprNode::Closure(n, saved) => {
                            self.tasks.push(Task::Close(
                                n,
                                saved.len(),
                                matches!(e.ty, Type::Cont(..)),
                            ));
                            for cell in saved.iter().rev() {
                                self.tasks.push(Task::Expr(cell, h));
                            }
                        }
                        ExprNode::Place(p, copy) => {
                            let a = self.place(p)?;
                            self.record(&a, e.offset, if *copy { "read" } else { "move" }, None)?;
                            let slot = self.place_mut(&a)?;
                            let v = if *copy {
                                slot.clone()
                            } else {
                                mem::replace(slot, Value::Moved)
                            };
                            self.put(v)
                        }
                        ExprNode::Load(r) => {
                            let a = self.addr(*r)?;
                            self.record(&a, e.offset, "load", None)?;
                            let v = self.referent(&a)?.clone();
                            self.put(v)
                        }
                        ExprNode::ForEach(id, seq, body) => {
                            self.tasks.push(Task::StartLoop(*id, body, h));
                            self.tasks.push(Task::Expr(seq, h));
                        }
                        ExprNode::Primitive(op, vs) => self.operands(op, vs, e.offset, h)?,
                        ExprNode::If(c, a, b) => {
                            self.tasks.push(Task::Choose(a, b, h));
                            self.tasks.push(Task::Expr(c, h))
                        }
                        ExprNode::Block(ss, out) => {
                            let start = self.frame().owners.len();
                            self.tasks.push(Task::Exit(start));
                            let block_exit = self.tasks.len();
                            self.tasks.push(Task::Expr(out, h));
                            for (s, at) in ss.iter().zip(&e.statement_offsets).rev() {
                                self.tasks.push(Task::Stmt(s, *at, h, block_exit))
                            }
                        }
                        ExprNode::Call(n, _, args) => {
                            self.tasks.push(Task::Call(n, h));
                            for a in args.iter().rev() {
                                self.tasks.push(Task::Actual(a, h))
                            }
                        }
                        ExprNode::Invoke(f, args) => {
                            self.tasks.push(Task::Invoke(args.len(), h));
                            for a in args.iter().rev() {
                                self.tasks.push(Task::Expr(a, h))
                            }
                            self.tasks.push(Task::Expr(f, h))
                        }
                        ExprNode::Match(Scrutinee::Owned(s) | Scrutinee::Outcome(s), arms) => {
                            self.tasks.push(Task::OwnedMatch(arms, h));
                            self.tasks.push(Task::Expr(s, h))
                        }
                        ExprNode::Match(Scrutinee::Shared(r), arms) => {
                            let a = self.addr(*r)?;
                            self.record(&a, e.offset, "match-ref", None)?;
                            let (index, args) = match self.datum(&a)? {
                                Datum::Nil => (0, vec![]),
                                Datum::Bool(b) => (1, vec![Arg::Val(Value::Bool(*b))]),
                                Datum::Num(n) => (2, vec![Arg::Val(Value::U32(*n))]),
                                Datum::Sym(s) => (3, vec![Arg::Val(Value::Symbol(s.clone()))]),
                                Datum::Cons(..) => {
                                    let mut child = a.clone();
                                    child.children.push(0);
                                    let mut tail = a;
                                    tail.children.push(1);
                                    (4, vec![Arg::Shared(child), Arg::Shared(tail)])
                                }
                            };
                            self.tag(arms, index, args, h)
                        }
                    }
                }
                Task::BindOk(id, block_exit) => match self.value()? {
                    Value::Success(v) => self.bind(id, Arg::Val(*v)),
                    failure @ Value::Failure(_) => {
                        self.tasks.truncate(block_exit);
                        self.put(failure);
                    }
                    _ => return Err(fault("expected a checked Result")),
                },
                Task::Stmt(s, at, height, block_exit) => {
                    let h = descend(height)?;
                    match s {
                        Stmt::BindOk(id, e) => {
                            self.tasks.push(Task::BindOk(*id, block_exit));
                            self.tasks.push(Task::Expr(e, h));
                        }
                        Stmt::Bind(id, _, _, e) => {
                            self.tasks.push(Task::Bind(*id));
                            self.tasks.push(Task::Expr(e, h))
                        }
                        Stmt::Drop(e) => {
                            self.tasks.push(Task::Drop);
                            self.tasks.push(Task::Expr(e, h))
                        }
                        Stmt::Borrow {
                            id,
                            input,
                            projection,
                            via,
                            ..
                        } => {
                            let backing = self.place(input)?;
                            let mut projected = backing.clone();
                            projected.fields.extend_from_slice(projection);
                            if let Some(n) = via {
                                self.tasks.push(Task::BindBorrow(*id, projected, at));
                                self.activations += 1;
                                self.frames.push(Frame {
                                    activation: self.activations,
                                    label: n.clone(),
                                    ..Frame::default()
                                });
                                self.bind(0, Arg::Shared(backing));
                                self.tasks.push(Task::Return);
                                self.tasks.push(Task::Exit(0));
                                self.tasks.push(Task::View(&self.module.views[n], 0, h));
                            } else {
                                self.record(&projected, at, "issue", None)?;
                                self.bind(*id, Arg::Shared(projected));
                            }
                        }
                        Stmt::Touch(r) => {
                            let a = self.addr(*r)?;
                            self.record(&a, at, "touch", None)?;
                            if a.children.is_empty() {
                                self.referent(&a)?;
                            } else {
                                self.datum(&a)?;
                            }
                        }
                        Stmt::Assign(p, e) | Stmt::Replace(p, e) => {
                            self.tasks.push(Task::Set(
                                self.place(p)?,
                                matches!(s, Stmt::Replace(..)),
                                at,
                            ));
                            self.tasks.push(Task::Expr(e, h))
                        }
                        Stmt::Write(r, e) => {
                            self.tasks.push(Task::Set(self.addr(*r)?, true, at));
                            self.tasks.push(Task::Expr(e, h))
                        }
                    }
                }
                Task::View(v, i, height) => {
                    let h = descend(height)?;
                    if let Some((_, _, e)) = v.locals.get(i) {
                        self.tasks.push(Task::View(v, i + 1, h));
                        self.tasks.push(Task::Bind(i + 1));
                        self.tasks.push(Task::Expr(e, h))
                    }
                }
                Task::Actual(a, h) => match a {
                    Actual::Owned(e) => self.tasks.push(Task::Expr(e, h)),
                    Actual::Share(p) => {
                        descend(h)?;
                        let a = self.place(p)?;
                        self.operands.push(Arg::Shared(a))
                    }
                    Actual::Reborrow(r) => {
                        descend(h)?;
                        let a = self.addr(*r)?;
                        self.operands.push(Arg::Shared(a))
                    }
                },
                Task::InspectCollection(place, offset, h) => {
                    descend(h)?;
                    let address = self.place(place)?;
                    self.record(&address, offset, "read", None)?;
                    self.operands.push(Arg::Shared(address));
                }
                Task::StartList(operation, h) => self.start_list(operation, h)?,
                Task::AfterList(walk, saved, h) => self.after_list(walk, saved, h)?,
                Task::OpenStream(format, op, offset, height) => {
                    if self.proof {
                        return Err(err(
                            Kind::StaticError,
                            offset,
                            "host I/O during proof replay",
                        ));
                    }
                    let callback = self.value()?;
                    let Value::String(path) = self.value()? else {
                        return Err(fault("expected a stream path"));
                    };
                    self.host.set_request_site(offset);
                    match self.host.open_read(&path) {
                        Ok(reader) => self.tasks.push(Task::ReadStream(Stream {
                            records: record_stream::Records::new(reader),
                            format,
                            callback,
                            op,
                            offset,
                            height,
                        })),
                        Err(e) => self.put(finish(op, offset, Err(e), |()| Value::Unit)?),
                    }
                }
                Task::ReadStream(mut stream) => match stream.next() {
                    Ok(Some(record)) => {
                        let h = stream.height;
                        self.put(stream.callback.clone());
                        self.put(record);
                        self.tasks.push(Task::AfterRecord(stream));
                        self.tasks.push(Task::Invoke(1, h));
                    }
                    result => {
                        self.put(finish(
                            stream.op,
                            stream.offset,
                            result.map(|_| ()),
                            |()| Value::Unit,
                        )?);
                    }
                },
                Task::AfterRecord(stream) => match self.value()? {
                    Value::Unit | Value::Bool(true) => self.tasks.push(Task::ReadStream(stream)),
                    Value::Bool(false) => {
                        self.put(finish(stream.op, stream.offset, Ok(()), |()| Value::Unit)?)
                    }
                    _ => return Err(fault("invalid record callback result")),
                },
                Task::StartLoop(id, body, h) => {
                    let Value::List(xs) = self.value()? else {
                        return Err(fault("for-each expected list"));
                    };
                    self.tasks.push(Task::Loop(xs.into_iter(), id, body, h));
                }
                Task::Loop(mut xs, id, body, h) => {
                    if let Some(x) = xs.next() {
                        let start = self.frame().owners.len();
                        self.bind(id, Arg::Val(x));
                        self.tasks.push(Task::Loop(xs, id, body, h));
                        self.tasks.push(Task::Exit(start));
                        self.tasks.push(Task::Drop);
                        self.tasks.push(Task::Expr(body, h));
                    } else {
                        self.put(Value::Unit);
                    }
                }
                Task::Handle(names, body, h) => {
                    let mut group = Handler::default();
                    for name in names.rsplit(',') {
                        group.clauses.insert(name, self.value()?);
                    }
                    self.handlers.push(group);
                    self.tasks.push(Task::LeaveHandler(h));
                    self.tasks.push(Task::Expr(body, h));
                }
                Task::Defer => {
                    // Leave the reply on the operand stack. This suffix belongs
                    // to the matching frame, even with inner groups suspended.
                    let action = self.value()?;
                    let frame = self
                        .suspended
                        .last_mut()
                        .and_then(|s| s.first_mut())
                        .ok_or_else(|| fault("missing suspended handler"))?;
                    frame.after.push(action);
                }
                Task::LeaveHandler(h) => {
                    let frame = self
                        .handlers
                        .pop()
                        .ok_or_else(|| fault("missing handler"))?;
                    if !frame.after.is_empty() {
                        self.tasks.push(Task::AfterAnswer(frame.after, h));
                    }
                }
                Task::AfterAnswer(mut actions, h) => {
                    // The body succeeded and its frame is out of scope.
                    let action = actions
                        .pop()
                        .ok_or_else(|| fault("missing answer callback"))?;
                    let answer = self.value()?;
                    self.put(action);
                    self.put(answer);
                    if !actions.is_empty() {
                        self.tasks.push(Task::AfterAnswer(actions, h));
                    }
                    self.tasks.push(Task::Invoke(1, h));
                }
                Task::Perform(name, count, offset, h) => self.perform(name, count, offset, h)?,
                Task::RestoreHandlers => {
                    let groups = self
                        .suspended
                        .pop()
                        .ok_or_else(|| fault("missing suspended handlers"))?;
                    self.handlers.extend(groups);
                }
                Task::Primitive(op, n, offset) => {
                    let at = self
                        .operands
                        .len()
                        .checked_sub(n)
                        .ok_or_else(|| fault("missing primitive operand"))?;
                    let args = self.operands.split_off(at);
                    if is_host_primitive(op) {
                        let result = self.effect(op, &args, offset)?;
                        self.put(result);
                        continue;
                    }
                    if is_script_primitive(op) {
                        let mut args = args.into_iter();
                        let borrowed = if matches!(args.as_slice().first(), Some(Arg::Shared(_))) {
                            match args.next() {
                                Some(Arg::Shared(a)) => Some(a),
                                _ => unreachable!(),
                            }
                        } else {
                            None
                        };
                        let values = args
                            .map(|a| match a {
                                Arg::Val(v) => Ok(v),
                                _ => Err(fault("invalid script operand")),
                            })
                            .collect::<Result<Vec<_>>>()?;
                        let result = if let Some(address) = borrowed {
                            script::inspect_collection(op, self.referent(&address)?, values)
                        } else {
                            script::evaluate(op, values)
                        };
                        self.put(result.ok_or_else(|| fault("invalid script operands"))?);
                        continue;
                    }
                    let mut it = args.into_iter();
                    let mut next = || match it.next() {
                        Some(Arg::Val(v)) => Ok(v),
                        _ => Err(fault("expected value")),
                    };
                    let v = match (op, next()?, if n == 2 { Some(next()?) } else { None }) {
                        ("#success", v, None) => Value::Success(Box::new(v)),
                        ("#failure", Value::String(msg), None) => Value::Failure(msg),
                        ("#tagged", Value::Pair(ok, rest), None) => {
                            let Value::Pair(item, diag) = *rest else {
                                return Err(fault("invalid result payload"));
                            };
                            match (*ok, *diag) {
                                (Value::Bool(true), _) => Value::Success(item),
                                (Value::Bool(false), Value::String(msg)) => Value::Failure(msg),
                                _ => return Err(fault("invalid result tag")),
                            }
                        }
                        ("#checked", Value::Pair(flag, item), Some(Value::String(msg))) => {
                            match *flag {
                                Value::Bool(true) => Value::Success(item),
                                Value::Bool(false) => Value::Failure(msg),
                                _ => return Err(fault("invalid checked flag")),
                            }
                        }
                        ("pair", a, Some(b)) => Value::Pair(Box::new(a), Box::new(b)),
                        ("cons", Value::Datum(a), Some(Value::Datum(b))) => {
                            Value::Datum(Datum::Cons(Box::new(a), Box::new(b)))
                        }
                        ("add", Value::U32(a), Some(Value::U32(b))) => {
                            Value::U32(a.wrapping_add(b))
                        }
                        ("is-zero", Value::U32(n), None) => Value::Bool(n == 0),
                        ("symbol-equal", Value::Symbol(a), Some(Value::Symbol(b))) => {
                            Value::Bool(a == b)
                        }
                        ("bool->datum", Value::Bool(b), None) => Value::Datum(Datum::Bool(b)),
                        ("u32->datum", Value::U32(n), None) => Value::Datum(Datum::Num(n)),
                        ("symbol->datum", Value::Symbol(s), None) => Value::Datum(Datum::Sym(s)),
                        _ => return Err(fault("invalid primitive operands")),
                    };
                    self.put(v)
                }
                Task::Choose(a, b, h) => {
                    let c = self.value()?;
                    match c {
                        Value::Bool(x) => self.tasks.push(Task::Expr(if x { a } else { b }, h)),
                        _ => return Err(fault("nonboolean guard")),
                    }
                }
                Task::OwnedMatch(arms, h) => {
                    let d = self.value()?;
                    let (i, args) = match d {
                        Value::Success(v) => (0, vec![Arg::Val(*v)]),
                        Value::Failure(msg) => (1, vec![Arg::Val(Value::String(msg))]),
                        Value::Datum(mut d) => match &mut d {
                            Datum::Nil => (0, vec![]),
                            Datum::Bool(b) => (1, vec![Arg::Val(Value::Bool(*b))]),
                            Datum::Num(n) => (2, vec![Arg::Val(Value::U32(*n))]),
                            Datum::Sym(s) => (3, vec![Arg::Val(Value::Symbol(mem::take(s)))]),
                            Datum::Cons(..) => {
                                let (h, t) = d.take_children().unwrap();
                                (
                                    4,
                                    vec![Arg::Val(Value::Datum(h)), Arg::Val(Value::Datum(t))],
                                )
                            }
                        },
                        _ => return Err(fault("invalid match scrutinee")),
                    };
                    self.tag(arms, i, args, h)
                }
                Task::BindBorrow(id, address, at) => {
                    self.record(&address, at, "issue", None)?;
                    self.bind(id, Arg::Shared(address));
                }
                Task::Bind(id) => {
                    let v = self.value()?;
                    self.bind(id, Arg::Val(v))
                }
                Task::Drop => {
                    let old = self.value()?;
                    self.tasks.push(Task::Clean(vec![old], None))
                }
                Task::Set(a, complete, at) => {
                    let v = self.value()?;
                    let old = self.place_mut(&a)?;
                    if complete && matches!(old, Value::Moved) {
                        return Err(fault("replaced moved value"));
                    }
                    let old = mem::replace(old, v);
                    self.record(&a, at, "exchange", None)?;
                    self.tasks.push(Task::Clean(vec![old], Some((a, at))))
                }
                Task::Close(name, count, control) => {
                    let mut saved = Vec::with_capacity(count);
                    for _ in 0..count {
                        saved.push(self.value()?);
                    }
                    saved.reverse();
                    if control {
                        self.continuation(name, saved)?
                    } else {
                        self.put(Value::Closure(name.to_owned(), saved.into()))
                    }
                }
                Task::Call(n, h) => self.call(n, h)?,
                Task::Invoke(arity, h) => {
                    let at = self
                        .operands
                        .len()
                        .checked_sub(arity + 1)
                        .ok_or_else(|| fault("missing callee"))?;
                    let n = match self.operands.remove(at) {
                        Arg::Val(Value::Function(n)) => n,
                        Arg::Val(Value::Continuation(id, n, saved)) => {
                            self.host.control_event(ControlEvent::Resume(id));
                            if n == RESUME_OPERATION {
                                // Its argument is now the top of the operand stack.
                                debug_assert!(arity == 1 && saved.is_empty());
                                continue;
                            }
                            self.operands
                                .splice(at..at, saved.into_iter().map(Arg::Val));
                            n
                        }
                        Arg::Val(Value::Closure(n, saved)) => {
                            self.operands
                                .splice(at..at, saved.iter().cloned().map(Arg::Val));
                            n
                        }
                        _ => return Err(fault("invalid dynamic call")),
                    };
                    self.call(&n, h)?
                }
                Task::Exit(start) => {
                    let ids = self.frame().owners.split_off(start);
                    let mut work = Vec::with_capacity(ids.len());
                    for id in ids {
                        work.push(
                            self.store
                                .remove(&id)
                                .ok_or_else(|| fault("retired root"))?,
                        )
                    }
                    self.tasks.push(Task::Clean(work, None))
                }
                Task::Clean(mut work, watch) => {
                    if let Some(v) = work.pop() {
                        if let Some((a, at)) = &watch {
                            self.record(a, *at, "cleanup", Some(tag(&v)))?;
                        }
                        match v {
                            Value::Success(v) => work.push(*v),
                            Value::List(xs) => work.extend(xs.into_iter().rev()),
                            Value::Map(xs) => work.extend(xs.into_values().rev()),
                            Value::Pair(a, b) => {
                                work.push(*b);
                                work.push(*a)
                            }
                            Value::Datum(mut d) => {
                                if let Some((a, b)) = d.take_children() {
                                    work.push(Value::Datum(b));
                                    work.push(Value::Datum(a));
                                }
                            }
                            _ => {}
                        }
                        self.tasks.push(Task::Clean(work, watch))
                    }
                }
                Task::Return => {
                    self.frames.pop();
                }
            }
        }
        self.value()
    }
}

fn tag(v: &Value) -> &'static str {
    match v {
        Value::Datum(d) => datum_tag(d),
        Value::List(_) => "List",
        Value::Map(_) => "Map",
        Value::Pair(..) => "Pair",
        Value::Success(_) | Value::Failure(_) => "Result",
        Value::Moved => "hole",
        Value::Unit => "Unit",
        Value::Bool(_) => "Bool",
        Value::U32(_) => "U32",
        Value::I64(_) => "I64",
        Value::F64(_) => "F64",
        Value::Date(_) => "Date",
        Value::Symbol(_) => "Symbol",
        Value::String(_) => "String",
        Value::Json(_) => "Json",
        Value::Bytes(_) => "Bytes",
        Value::Function(_) | Value::Closure(..) => "Fn",
        Value::Continuation(..) => "Cont",
    }
}
fn datum_tag(d: &Datum) -> &'static str {
    match d {
        Datum::Cons(..) => "cons",
        Datum::Nil => "nil",
        Datum::Bool(_) => "bool",
        Datum::Num(_) => "num",
        Datum::Sym(_) => "sym",
    }
}
