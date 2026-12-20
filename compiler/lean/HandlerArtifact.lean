import EffectHandlers
import IOArtifact

/-! Translation validation for a fragment of tail-resumptive handlers.
The reader, signature checks, closure conversion and renderer use the original
source. A successful comparison gives the emitted bytes the semantics of the
checked program via EffectHandlers. Rust compilation and host code are trusted.
-/
namespace Risp.HandlerArtifact
open IOReader (Tree)
open IOCompiler (Val)
open EffectHandlers

inductive Signature where
  | output | input
  deriving DecidableEq, Repr

inductive Payload where
  | literal (s : String)
  | request (key : String) (site : Nat) (before : Option String)

structure Send where
  key : String
  site : Nat
  arg : Payload

inductive Action where
  | quiet | print (site : Nat) | eprint (site : Nat) | write (site : Nat)
  | read (site : Nat) | fixed (value : String)

structure Clause where
  key : String
  resumeSite : Nat
  action : Action

structure Producer where
  name : String
  id : Nat
  send : Send

structure Entry where
  name : String
  id : Nat
  pathParam : Bool
  producer : Producer
  clauses : List Clause

structure Module where
  producers : List Producer := []
  entries : List Entry := []

/-- Binding positions in the handler grammars exclude core syntax, control
forms and primitive names. Operation labels use the literal-symbol grammar. -/
def validBinder (s : String) : Bool :=
  LastUse.Front.validBinder s && (IOFront.binder s).toOption.isSome &&
    !["String","Bytes","Json","I64","F64","Date","Map","List","Result","Cont","cont",
      "effect","handle","perform","resume","let-ok","result-ok","result-err","match-result",
      "from-checked","from-tagged","for-each","list","map-empty","string-concat","string-equal",
      "format-u32","parse-u32","string-trim","string-contains","string-split","string-join"].contains s &&
    !IOEffects.Effect.all.any (fun op => s == op.name || s == "try-" ++ op.name)

private def ident := validBinder

def qualified (s : String) : Bool :=
  match s.splitOn "." with
  | [family,op] => LastUse.Front.identifier family && LastUse.Front.identifier op
  | _ => false

private abbrev Ops := List (String × Signature)

private def signature : Tree → Except String (String × Signature)
  | .group [.atom op _, .group [.atom "String" _] _, .atom "Unit" _] _ => pure (op,.output)
  | .group [.atom op _, .group [] _, .atom "String" _] _ => pure (op,.input)
  | _ => throw "expected (op (String) Unit) or (op () String)"

private def readPayload (ops : Ops) : Tree → Except String Payload
  | .text s _ => pure (.literal s)
  | .group [.atom "perform" _, .atom key _] site => do
    unless ops.lookup key == some .input do throw s!"expected () → String operation {key}"
    return .request key site none
  | .group [.atom "string-concat" _, .text s _,
      .group [.atom "perform" _, .atom key _] site] _ => do
    unless ops.lookup key == some .input do throw s!"expected () → String operation {key}"
    return .request key site (some s)
  | _ => throw "unsupported operation argument"

private def readOutput (path : Option String) (msg k : String) (body : Tree) :
    Except String (Nat × Action) := do
  let (tail,act) ← match body with
    | .group [.atom "begin" _, first, tail] _ => do
      let act : Action ← match first with
        | .group [.atom "print" _, .atom x _] site =>
          if x == msg then pure (.print site) else throw "expected message"
        | .group [.atom "eprint" _, .atom x _] site =>
          if x == msg then pure (.eprint site) else throw "expected message"
        | .group [.atom "write-file" _, .atom p _, .atom x _] site =>
          if path == some p && x == msg then pure (.write site) else throw "invalid write operands"
        | _ => throw "unsupported output action"
      pure (tail, act)
    | _ => pure (body, .quiet)
  let .group [.atom "resume" _, .atom h _, .group [.atom "unit" _] _] site := tail
    | throw "expected a tail resume with (unit)"
  unless h == k do throw "wrong continuation"
  return (site,act)

private def readClause (ops : Ops) (path : Option String) (t : Tree) :
    Except String Clause := do
  let .group [.atom key _, .group params _, body] _ := t | throw "invalid clause"
  match ops.lookup key, params with
  | some .output, [.atom msg _, .atom k _] =>
    unless ident msg && ident k && msg != k && ![some msg,some k].contains path do
      throw "invalid or shadowed clause binder"
    let (site,act) ← readOutput path msg k body
    return ⟨key,site,act⟩
  | some .input, [.atom k _] =>
    let .group [.atom "resume" _, .atom h _, reply] site := body
      | throw "expected a tail resume with a String"
    unless ident k && k == h && path != some k do throw "invalid continuation"
    match reply with
    | .group [.atom "read-line" _] atByte => return ⟨key,site,.read atByte⟩
    | .text s _ => return ⟨key,site,.fixed s⟩
    | _ => throw "expected (read-line) or a string literal"
  | _, _ => throw s!"unknown operation or wrong clause arity for {key}"

private def readEntry (ops : Ops) (defs : List Producer) (name : String) (id : Nat)
    (params : List Tree) (body : Tree) : Except String Entry := do
  let path ← match params with
    | [] => pure none
    | [.group [.atom p _, .atom "String" _] _] =>
      if ident p then pure (some p) else throw "invalid path binder"
    | _ => throw "expected zero arguments or a String path"
  let .group (.atom "handle" _ :: .group [.atom callee _] _ :: clauses) _ := body
    | throw "expected a handler around a nullary producer call"
  let some producer := defs.find? (·.name == callee) | throw "expected earlier producer"
  let arms ← clauses.mapM (readClause ops path)
  unless !arms.isEmpty && (arms.map Clause.key).eraseDups.length == arms.length do
    throw "missing or duplicate handler clauses"
  let writes := arms.filter fun c => match c.action with | .write _ => true | _ => false
  unless writes.length ≤ 1 do throw "multiple captures of an owned path"
  return ⟨name,id,path.isSome,producer,arms⟩

def prepareForms (forms : List Tree) : Except String Module := do
  let mut ops : Ops := []
  let mut names : List String := []
  let mut m : Module := {}
  let mut nextId := 0
  for form in forms do
    match form with
    | .group (.atom "effect" _ :: .atom family _ :: decls) _ =>
      unless ident family && !names.contains family && !decls.isEmpty do throw "invalid effect"
      names := family :: names
      for decl in decls do
        let (op,sig) ← signature decl
        let key := family ++ "." ++ op
        unless LastUse.Front.identifier op && (ops.lookup key).isNone do throw "invalid or duplicate operation"
        ops := (key,sig) :: ops
    | .group [.atom "def" _, .atom name _, .group [] _, .group params _, .atom "Unit" _, body] _ =>
      unless ident name && !names.contains name do throw "invalid or duplicate definition"
      names := name :: names
      match body with
      | .group [.atom "perform" _, .atom key _, arg] site =>
        unless params.isEmpty && ops.lookup key == some .output do
          throw "expected a nullary producer with a String → Unit operation"
        let send := Send.mk key site (← readPayload ops arg)
        m := { m with producers := ⟨name,nextId,send⟩ :: m.producers }
        nextId := nextId + 1
      | _ =>
        let e ← readEntry ops m.producers name nextId params body
        m := { m with entries := e :: m.entries }
        nextId := nextId + 1 + e.clauses.length
    | _ => throw "unsupported declaration in handler fragment"
  unless !m.entries.isEmpty do throw "no handler definition"
  return m

def prepare (bytes : ByteArray) : Except String Module := do
  let some src := String.fromUTF8? bytes | throw "invalid UTF-8"
  prepareForms (← IOReader.readStringWith src true qualified)

/- The same checked IR drives both the byte renderer and the two semantics. -/
def Send.program (s : Send) : Program false :=
  let emit := fun msg => Program.perform s.site s.key [.str msg] .done
  match s.arg with
  | .literal msg => emit msg
  | .request key site before =>
    .perform site key [] (fun v => match v with
      | .str value => emit (before.getD "" ++ value)
      | _ => .failed "expected a String reply")

def Send.row (s : Send) : Row :=
  match s.arg with
  | .literal _ => [.operation s.key]
  | .request key .. => [.operation key, .operation s.key]

private theorem send_admits (s : Send) : Admits s.row s.program := by
  cases s with
  | mk key site arg =>
    cases arg <;> simp [Send.program,Send.row,Admits]
    intro v
    cases v <;> simp [Admits]

def Clause.program (c : Clause) (path : String) (args : List Val) : Program true :=
  let msg := match args with | [.str s] => s | _ => ""
  let finish := Program.resume c.resumeSite .unit
  match c.action with
  | .quiet => finish
  | .print site => .ask (.print msg) (fun _ => finish) site
  | .eprint site => .ask (.eprint msg) (fun _ => finish) site
  | .write site => .ask (.writeFile path msg) (fun _ => finish) site
  | .read site => .ask .readLine (fun s => .resume c.resumeSite (.str s)) site
  | .fixed s => .resume c.resumeSite (.str s)

def Clause.row (c : Clause) : Row :=
  match c.action with
  | .quiet | .fixed _ => []
  | .print _ => [.host .print]
  | .eprint _ => [.host .eprint]
  | .write _ => [.host .writeFile]
  | .read _ => [.host .readLine]

def Entry.find (e : Entry) (key : String) := e.clauses.find? (·.key == key)
def Entry.selects (e : Entry) (key : String) := (e.find key).isSome
def Entry.effects (e : Entry) (key : String) := ((e.find key).map Clause.row).getD []
def Entry.row (e : Entry) := residual e.selects e.producer.send.row e.effects

/-- The CLI presents the host labels once each in the canonical effect order. -/
def Entry.hosts (e : Entry) : List IOEffects.Effect :=
  IOEffects.Effect.all.filter fun op => decide (Label.host op ∈ e.row)

theorem Entry.mem_hosts (e : Entry) (op : IOEffects.Effect) :
    op ∈ e.hosts ↔ Label.host op ∈ e.row := by
  simp [hosts]

def Entry.program (e : Entry) (path : String) : Program false :=
  .handle e.selects (fun key args => match e.find key with
    | some c => c.program path args
    | none => .failed "missing handler clause") e.producer.send.program .done

private theorem clause_admits (c : Clause) (path : String) (args : List Val) :
    Admits c.row (c.program path args) := by
  cases c with
  | mk key site action =>
    cases action <;> first | exact True.intro | exact ⟨List.mem_cons_self,fun _ => True.intro⟩

theorem entry_admits (e : Entry) (path : String) : Admits e.row (e.program path) := by
  refine ⟨e.producer.send.row,e.effects,send_admits _,?_,List.Subset.refl _,fun _ => trivial⟩
  intro key args _ _
  simp only [Entry.effects]
  cases h : e.find key with
  | none => exact True.intro
  | some c => exact clause_admits c path args

def hostsOnly (e : Entry) : Bool :=
  e.row.all fun l => match l with | .host _ => true | .operation _ => false

theorem closed_entry {e : Entry} (ok : hostsOnly e = true) : Closed e.row := by
  intro key hit
  exact Bool.false_ne_true (List.all_eq_true.mp ok _ hit)

def effects (src : ByteArray) (name : String) : Except String (List IOEffects.Effect) := do
  let m ← prepare src
  let some e := m.entries.find? (·.name == name) | throw "expected a handled entry"
  unless hostsOnly e do throw "unhandled operation in entry"
  return e.hosts


/- Keep an independent specification for the handler and continuation runtime,
so edits to the emitter's templates cannot silently change the accepted code. -/
def continuationRuntime := r#"
struct Continuation<A, R> {
    id: u64,
    body: Box<dyn FnOnce(A, &mut ControlRun<'_>) -> std::io::Result<R>>,
}

impl<A, R> Continuation<A, R> {
    fn new(
        body: impl FnOnce(A, &mut ControlRun<'_>) -> std::io::Result<R> + 'static,
        run: &mut ControlRun<'_>,
    ) -> std::io::Result<Self> {
        let id = run.next;
        run.next = id.checked_add(1).ok_or_else(|| std::io::Error::other("continuation identifier exhausted"))?;
        run.io.control_event(risp_host::ControlEvent::Create(id));
        Ok(Self { id, body: Box::new(body) })
    }

    fn resume(self, arg: A, run: &mut ControlRun<'_>) -> std::io::Result<R> {
        run.io.control_event(risp_host::ControlEvent::Resume(self.id));
        (self.body)(arg, run)
    }
}
"#
def runtime := r#"
// Handler frames belong to one invocation. A clause executes outside its
// matching handle, so even a request for the same operation can delegate.
struct ControlRun<'a> {
    io: &'a mut dyn HostIo,
    next: u64,
    active: Option<std::rc::Rc<HandlerFrame>>,
}

impl<'a> ControlRun<'a> {
    fn new(io: &'a mut dyn HostIo) -> Self {
        Self { io, next: 0, active: None }
    }

    fn handle<T>(
        &mut self,
        mut frame: HandlerFrame,
        body: impl FnOnce(&mut Self) -> std::io::Result<T>,
    ) -> std::io::Result<T> {
        let outer = self.active.take();
        frame.outer = outer.clone();
        self.active = Some(std::rc::Rc::new(frame));
        let result = body(self);
        self.active = outer;
        result
    }

    fn perform<H, T>(
        &mut self,
        name: &str,
        lookup: impl Fn(&HandlerFrame) -> Option<H>,
        clause: impl FnOnce(H, Continuation<T, T>, &mut Self) -> std::io::Result<T>,
    ) -> std::io::Result<T> {
        let mut cursor = self.active.as_deref();
        while let Some(frame) = cursor {
            if let Some(handler) = lookup(frame) {
                let outer = frame.outer.clone();
                // Tail-only resumption returns a reply to the suspended Rust
                // call. Reinstall the entire stack before that call continues.
                let k = Continuation::new(|value, _| Ok(value), self)?;
                let suspended = std::mem::replace(&mut self.active, outer);
                let result = clause(handler, k, self);
                self.active = suspended;
                return result;
            }
            cursor = frame.outer.as_deref();
        }
        Err(std::io::Error::other(format!("unhandled operation {name}")))
    }
}
"# ++ continuationRuntime

private structure Slot where
  key : String
  sig : Signature
  id : Nat

private structure Counters where
  next : Nat := 0
  slots : List Slot := []

private abbrev Emit := StateT Counters (Except String)

private def temp : Emit String := do
  let i := (← get).next
  modify fun s => { s with next := i+1 }
  return s!"tmp{i}"

private def slot (key : String) (sig : Signature) : Emit Nat := do
  let slots := (← get).slots
  if let some op := slots.find? (·.key == key) then
    unless op.sig == sig do throw "inconsistent operation type"
    return op.id
  let n := slots.length
  modify fun s => { s with slots := ⟨key,sig,n⟩ :: slots }
  return n

private def stringLit (s : String) : Emit String :=
  liftM (IOArtifact.renderLocal .controlClosure [] (.lit (.str s)))

private def callbackTy (sig : Signature) : String :=
  let (args,out) := match sig with
    | .input => ("Continuation<String, String>", "String")
    | .output => ("String, Continuation<(), ()>", "()")
  s!"std::rc::Rc<dyn Fn({args}, &mut ControlRun<'_>) -> std::io::Result<{out}>>"

def function (id : Nat) (args : List String) (result body : String) : String :=
  let params := args.zipIdx.map fun (ty,i) => s!"x{i}: {ty}, "
  s!"\nfn g{id}({String.join params}host: &mut ControlRun<'_>) -> std::io::Result<{result}> " ++
    "{\n    Ok(" ++ body ++ ")\n}\n"

private def perform (key : String) (arg : Option String) : Emit String := do
  let (bindings,actuals) ← match arg with
    | none => pure ("","")
    | some s => do
      let tmp ← temp
      pure (s!"let {tmp} = {s}; ", s!"{tmp}, ")
  let id ← slot key (if arg.isSome then .output else .input)
  return "{ " ++ bindings ++ s!"host.perform(\"{key}\", |frame| frame.op{id}.clone(), " ++
    s!"|handler, k, host| handler({actuals}k, host))? " ++ "}"

private def producer (p : Producer) : Emit String := do
  let arg ← match p.send.arg with
    | .literal s => stringLit s
    | .request key _ before => do
      let reply ← perform key none
      match before with
      | none => pure reply
      | some s => pure ("{ let a0 = " ++ (← stringLit s) ++ "; let a1 = " ++ reply ++
          "; a0 + a1.as_str() }")
  return function p.id [] "()" (← perform p.send.key (some arg))

private def hostCall (name method : String) (site : Nat) (args : List String) : Emit String := do
  let mut bindings := ""
  let mut actuals := []
  for arg in args do
    let tmp ← temp
    bindings := bindings ++ s!"let {tmp} = {arg}; "
    actuals := actuals ++ ["&" ++ tmp]
  let call := s!"risp_io(host.io.{method}({", ".intercalate actuals}), \"{name}\", {site})?"
  if args.isEmpty then return call
  return "{ " ++ bindings ++ call ++ " }"

private def actionOutput (id : Nat) (capture : Bool) (effect : String) : String :=
  let params := (if capture then ["String"] else []) ++ ["String","Continuation<(), ()>"]
  let resume := if capture then "(x2).resume((), host)?" else "(x1).resume((), host)?"
  let body := if effect.isEmpty then resume else
    "{\n    std::mem::drop(" ++ effect ++ ");\n    " ++ resume ++ "\n}"
  function id params "()" body

private def lifted (id : Nat) (c : Clause) : Emit String := do
  let input := fun arg => function id ["Continuation<String, String>"] "String"
    ("(x0).resume(" ++ arg ++ ", host)?")
  match c.action with
  | .read site => return input (← hostCall "read-line" "read_line" site [])
  | .fixed value => return input (← stringLit value)
  | .quiet => return actionOutput id false ""
  | .print site => return actionOutput id false (← hostCall "print" "print" site ["x0"])
  | .eprint site => return actionOutput id false (← hostCall "eprint" "eprint" site ["x0"])
  | .write site => return actionOutput id true (← hostCall "write-file" "write_file" site ["x0","x1"])

private def entry (e : Entry) : Emit String := do
  let mut fields := ""
  for (c,i) in e.clauses.zipIdx do
    let sig := match c.action with | .read _ | .fixed _ => Signature.input | _ => .output
    let id ← slot c.key sig
    let tmp ← temp
    let name := s!"g{e.id+i+1}"
    let (binding,callback) := match c.action with
      | .write _ => ("let c0 = x0; ", s!"move |a0, a1, host| {name}(c0.clone(), a0, a1, host)")
      | _ => ("",name)
    fields := fields ++ s!"op{id}: Some(" ++ "{ " ++ binding ++
      s!"let {tmp}: {callbackTy sig} = std::rc::Rc::new({callback}); {tmp}" ++ " }), "
  let body := "{ let frame = HandlerFrame { " ++ fields ++
    "..Default::default() }; host.handle(frame, |host| Ok(" ++ s!"g{e.producer.id}(host)?))? " ++ "}"
  return function e.id (if e.pathParam then ["String"] else []) "()" body

private def frame (slots : List Slot) : String :=
  let byName := slots.mergeSort (fun a b => a.key ≤ b.key)
  "\n#[derive(Default)]\nstruct HandlerFrame {\n    outer: Option<std::rc::Rc<HandlerFrame>>,\n" ++
    String.join (byName.map fun s => s!"    op{s.id}: Option<{callbackTy s.sig}>,\n") ++ "}\n"

def support :=
  IOArtifact.prelude ++ "\nmod path_glob {\n" ++ IOArtifact.pathGlob ++ "\n}\n" ++
  "\nmod process_pipeline {\n" ++ IOArtifact.pipeline ++ "\n}\n" ++
  "\nmod everyday_io {\n" ++ IOArtifact.everydayIO ++ "\n}\n" ++
  "\nmod risp_host {\n" ++ IOArtifact.hostIO ++ "\n}\nuse risp_host::HostIo;\n" ++ IOArtifact.ioSupport

inductive Artifact where
  | module | script

private def wrapper (m : Module) : Except String String := do
  let some main := m.entries.find? (·.name == "main") | throw "script needs a handled main"
  -- The wrapper needs only the interface and whether pipeline I/O is possible.
  -- This fragment has no pipeline operations.
  let signature : IOFront.Definition := {
    name := main.name, params := if main.pathParam then [.str] else [], result := .unit
    decl := ⟨[],.lit .unit⟩, bodyOffset := 0, isPublic := true }
  IOArtifact.scriptWrapper [signature] .controlClosure (fun _ => some main.id)
    "    let host = &mut ControlRun::new(host);\n"

def render (kind : Artifact) (m : Module) : Except String String := do
  let producers := m.producers.map fun p => (p.name, producer p)
  let entries := m.entries.map fun e => (e.name, entry e)
  let clauses := m.entries.flatMap fun e => e.clauses.zipIdx.map fun (c,i) =>
    (s!"#lambda{e.id+i}", lifted (e.id+i+1) c)
  let ordered := (producers ++ entries ++ clauses).mergeSort (fun a b => a.1 ≤ b.1)
  let (bodies,state) ← (ordered.mapM Prod.snd).run {}
  let script ← match kind with | .module => pure "" | .script => wrapper m
  return support ++ runtime ++ String.join bodies ++ frame state.slots ++ script


/-- Reject any residual user operation in a handled entry. Compare the entire
translation unit, including the runtime, dynamic frame and optional wrapper. -/
def check (kind : Artifact) (src : ByteArray) (rust : String) : Except String Module := do
  let m ← prepare src
  unless m.entries.all hostsOnly do throw "unhandled operation in entry"
  let expected ← render kind m
  unless expected = rust do throw "Rust differs from checked handler translation"
  return m

theorem checked {kind src rust m} (ok : check kind src rust = .ok m) :
    prepare src = .ok m ∧ render kind m = .ok rust ∧ ∀ e ∈ m.entries, Closed e.row := by
  cases prep : prepare src with
  | error err => simp [check,prep,bind,Except.bind] at ok
  | ok p =>
    by_cases valid : p.entries.all hostsOnly = true
    · cases code : render kind p with
      | error err => simp [check,prep,valid,code,bind,Except.bind] at ok
      | ok text =>
        by_cases same : text = rust
        · simp [check,prep,valid,code,same,bind,Except.bind,pure,Except.pure] at ok
          subst m
          exact ⟨rfl, same ▸ code, fun e h => closed_entry (List.all_eq_true.mp valid e h)⟩
        · simp [check,prep,valid,code,same,bind,Except.bind,throw] at ok
    · simp [check,prep,valid,bind,Except.bind,throw] at ok

open ContLinear (report ControlObserver Usage)

/-- For any accepted pair and any handled entry in it, source discharge and
target frame dispatch have identical reports for every path, host and control
observer. Each trace is bounded by the row inferred from the entry's clauses.
This is a theorem about the semantics assigned by the renderer, not rustc. -/
theorem checked_execution {kind src rust m} (ok : check kind src rust = .ok m)
    {e : Entry} (member : e ∈ m.entries) (path : String)
    (host : IOEffects.Handler σ) (s : σ) (control : ControlObserver σ) :
    let p := e.program path
    let r := report host (execute [] p) s control
    prepare src = .ok m ∧ render kind m = .ok rust ∧
    Resolved (interpret p) ∧
    r = report host (resolve [] (interpret p)) s control ∧
    (∀ event ∈ r.events, Permitted e.row event) ∧ ∀ id, Usage id r := by
  obtain ⟨source, artifact, closed⟩ := checked ok
  exact ⟨source,artifact,handled_execution _ _ (entry_admits e path) (closed e member) host s control⟩

/-- A successful artifact check also certifies the row printed by the
independent effects query for every handled entry. Failed host requests count. -/
theorem checked_effects {kind src rust m} (ok : check kind src rust = .ok m)
    {e : Entry} {name : String} (lookup : m.entries.find? (·.name == name) = some e)
    (path : String) (host : IOEffects.Handler σ) (s : σ) (control : ControlObserver σ) :
    effects src name = .ok e.hosts ∧
    ∀ q site reply, ContLinear.Event.host q site reply ∈
      (report host (execute [] (e.program path)) s control).events → q.effect ∈ e.hosts := by
  have member := List.mem_of_find?_eq_some lookup
  obtain ⟨source, _, closed⟩ := checked ok
  constructor
  · have clean : hostsOnly e = true := by
      apply List.all_eq_true.mpr
      intro l hit
      cases l with
      | host _ => rfl
      | operation key => exact False.elim (closed e member key hit)
    simp [effects,source,lookup,clean,bind,Except.bind,pure,Except.pure]
  · intro q site reply hit
    have result := checked_execution ok member path host s control
    exact (e.mem_hosts q.effect).mpr (result.2.2.2.2.1 (.host q site reply) hit)

#print axioms checked_execution
#print axioms checked_effects
end Risp.HandlerArtifact
