import ContFront
import ContData
import IOArtifact

/-! Independent whole-module translation validation for explicit CPS.
Numeric globals and ABI types come from the checked source. Control instructions
come from the proved lowering. The resolved source expression contributes block
layout and the spelling of local type annotations. Any unsupported shape fails
closed. The native runtime text is pinned here, separately from the emitter. -/
namespace Risp.ContArtifact
open IOCompiler (Expr Rust)
open ContLinear (Native Operands)
open IOFront (Ty Definition ABI)

deriving instance DecidableEq for IOCompiler.Rust, IOCompiler.Plan

private def formatSupport := include_str "../../kernel/src/formats.rs"

private def runtime := r#"
// One context per top-level invocation, shared by ordinary calls, callbacks and resumes.
struct ControlRun<'a> {
    io: &'a mut dyn HostIo,
    next: u64,
}

impl<'a> ControlRun<'a> {
    fn new(io: &'a mut dyn HostIo) -> Self {
        Self { io, next: 0 }
    }
}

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

private abbrev Emit := StateT Nat (Except String)

namespace Loop
open ContLinear IOCompiler

/-- A direct tail call to the current function restarts the loop with its
evaluated arguments. A CPS backedge also carries the same held continuation. -/
def step (self : String) (regular : Calls false) (linear : Calls true)
    (again : (b : Bool) → List Val → Behavior b) (env : Env) : Native b → Behavior b
  | .value e => targetValue regular env e .done
  | .moveCall site e => targetValue regular env e (.transfer site)
  | .test cond y n => targetValue regular env cond fun
      | .boolean true => step self regular linear again env y
      | .boolean false => step self regular linear again env n
      | _ => .failed "expected Bool"
  | .letTemp id rhs rest => thenDo (exec regular linear env rhs)
      (fun x => step self regular linear again ((id,x)::env) rest)
  | .invoke dst vs => targetArgs regular env vs [] (if dst = self then again false else regular dst)
  | .boxCall dst vs site caps target => exec regular linear env (.boxCall dst vs site caps target)
  | .tailJump target xs => targetArgs regular env xs []
      (if target = self then again true else linear target)
  | .tailIndirect f xs => exec regular linear env (.tailIndirect f xs)
  | .boxIndirect f xs site caps target => exec regular linear env (.boxIndirect f xs site caps target)

private def direct (self : String) (r : Calls false) (k : Calls true) :
    (b : Bool) → List Val → Behavior b
  | false => r self
  | true => k self

private theorem step_correct (self : String) (r : Calls false)
    (k : Calls true) (env : Env) (ins : Native b) :
    step self r k (direct self r k) env ins = exec r k env ins := by
  induction ins generalizing env with
  | value | moveCall | boxCall | tailIndirect | boxIndirect => simp [step,exec]
  | test cond y n ihy ihn =>
    simp only [step,exec]
    apply congrArg (targetValue r env cond)
    funext v
    cases v <;> try rfl
    rename_i flag
    cases flag <;> simp [ihy,ihn]
  | letTemp id rhs rest ih₁ ih₂ => simp [step,exec,ih₂]
  | invoke target xs | tailJump target xs =>
    by_cases eq : target = self <;> simp [step,exec,direct,eq]

def run (target : Target) (d : Dispatch) (self : String) : Nat → (b : Bool) → List Val → Behavior b
  | 0, _, _ => .cutoff
  | n+1, b, vs => match target b self with
    | none => nativeRun target d (n+1) b self vs
    | some f =>
      if f.slots.length == vs.length then
        step self (nativeRun target d n false) (nativeRun target d n true)
          (run target d self n) (f.slots.zip vs) f.body
      else .failed "wrong arity"

private theorem correctBoth (target : Target) (d : Dispatch) (self : String) (fuel : Nat) :
    run target d self fuel = direct self (nativeRun target d fuel false) (nativeRun target d fuel true) := by
  induction fuel with
  | zero => funext b; cases b <;> rfl
  | succ n ih =>
    funext b vs
    cases b <;> unfold run <;> split <;> simp [direct, nativeRun, *, step_correct]

theorem correct (target : Target) (d : Dispatch) (self : String) (fuel : Nat) (b : Bool) :
    run target d self fuel b = nativeRun target d fuel b self := by
  rw [correctBoth]
  cases b <;> rfl

end Loop

private structure Ctx where
  defs : IOFront.Module
  indices : String → Option Nat
  abi : ABI
  locals : List (Nat × Ty)
  held : Option Nat
  loopName : Option String := none
  annotated : Bool := false

private def Ctx.global (ctx : Ctx) (name : String) : Emit String :=
  StateT.lift (IOArtifact.rustItem ctx.indices name)

private def Ctx.owner (ctx : Ctx) : Emit String := do
  let some i := ctx.held | throw "missing continuation slot"
  return s!"x{i}"

private def withHost (args : List String) := ", ".intercalate (args ++ ["host"])

/-- Reinstate the source-checked Rust type arguments only on the very operand
produced by the control lowering. All operations, globals, sites and argument
order must agree after erasing the explicit type applications. -/
private def Ctx.operand (ctx : Ctx) (body : Rust) (source : Expr) : Emit String := do
  let withItems ← if ctx.annotated then do
    unless IOCompiler.compile (IOFront.eraseItems source) = body do
      throw "type application differs from the lowered operand"
    pure (IOCompiler.compile source)
  else pure body
  IOArtifact.renderControlOperand ctx.abi ctx.defs ctx.indices ctx.locals withItems

private def args (ctx : Ctx) : Operands → IOCompiler.Args → Emit (List String)
  | .endArgs, .nil => pure []
  | .letArg e tail, .cons x xs => do
    let a ← ctx.operand e x
    return a :: (← args ctx tail xs)
  | _, _ => throw "wrong number of annotated operands"

private def splitFinal : IOCompiler.Args → Except String (IOCompiler.Args × Expr)
  | .nil => throw "CPS call has no continuation argument"
  | .cons x .nil => pure (.nil, x)
  | .cons x xs => do
    let (vs, k) ← splitFinal xs
    return (.cons x vs, k)

private def checkedItem (target item : String) : Emit String :=
  if IOFront.itemBase item == target then pure item else throw "type application has the wrong callee"

private def captures (target : String) : Expr → Emit IOCompiler.Args
  | .fnVal name _ => do
    unless name == target do throw "wrong continuation target"
    pure .nil
  | .close name _ cells => do
    unless name == target do throw "wrong continuation target"
    pure cells
  | _ => throw "expected a fresh continuation literal"

private def Ctx.call (ctx : Ctx) (name : String) (vs : List String) : Emit String := do
  return (← ctx.global name) ++ "(" ++ withHost vs ++ ")?"

private def rustTuple (vs : List String) :=
  if vs.isEmpty then "()" else "(" ++ ", ".intercalate vs ++ ",)"

private def Ctx.tailCall (ctx : Ctx) (name : String) (vs : List String) : Emit String := do
  if ctx.loopName == some name then
    return "{ next = " ++ rustTuple vs ++ "; continue 'recur }"
  ctx.call name vs

private def Ctx.boxed (ctx : Ctx) (target : String) (cells : List String) : Emit String := do
  let some cb := ctx.defs.find? (·.name == target) | throw "missing lifted continuation"
  unless !cb.isPublic && cb.captureCount == cells.length do throw "wrong capture layout"
  let [arg] := cb.params.drop cb.captureCount | throw "expected a unary continuation"
  let ty := (Ty.contTy arg cb.result).rust ctx.abi
  let targetName ← ctx.global target
  let i ← get
  set (i+1)
  let binds := cells.zipIdx.map fun (v, j) => s!"let c{j} = {v}; "
  let moved := (List.range cells.length).map fun j => s!"c{j}"
  let body := "move |a0, host| " ++ targetName ++ "(" ++ withHost (moved ++ ["a0"]) ++ ")"
  return "{ " ++ String.join binds ++ s!"let tmp{i}: {ty} = Continuation::new({body}, host)?; tmp{i}" ++ " }"

private def renderBody (ctx : Ctx) : Nat → Native b → Expr → Emit String
  | 0, _, _ => throw "artifact rendering depth exceeded"
  | n+1, instruction, .block inner => do
    return "{\n    " ++ (← renderBody ctx n instruction inner) ++ "\n}"
  | _, .value e, source => ctx.operand e source
  | _, .moveCall _ e, .invoke _ (.cons value .nil) => do
    let k ← ctx.owner
    return "(" ++ k ++ ").resume(" ++ withHost [← ctx.operand e value] ++ ")?"
  | n+1, .test cond yes no, .branch test y z => do
    let c ← ctx.operand cond test
    let left ← renderBody ctx n yes y
    let right ← renderBody ctx n no z
    return "if (" ++ c ++ ") { " ++ left ++ " } else { " ++ right ++ " }"
  | n+1, .letTemp id rhs next, .bind j t init rest => do
    unless id == j do throw "wrong local slot"
    let v ← renderBody {ctx with loopName := none} n rhs init
    return s!"let x{id}: {t} = {v};\n    " ++ (← renderBody ctx n next rest)
  | n+1, .letTemp _ rhs next, .dropThen first rest => do
    let v ← renderBody {ctx with loopName := none} n rhs first
    return "std::mem::drop(" ++ v ++ ");\n    " ++ (← renderBody ctx n next rest)
  | _, .invoke f xs, .call name es => do
    ctx.tailCall (← checkedItem f name) (← args ctx xs es)
  | _, .tailJump f xs, .call name es => do
    let (data, _) ← StateT.lift (splitFinal es)
    ctx.tailCall (← checkedItem f name) ((← args ctx xs data) ++ [← ctx.owner])
  | _, .tailIndirect f xs, .invoke funExpr es => do
    let (data, _) ← StateT.lift (splitFinal es)
    let callee ← ctx.operand f funExpr
    let vs ← args ctx xs data
    return "(" ++ callee ++ ")(" ++ withHost (vs ++ [← ctx.owner]) ++ ")?"
  | _, .boxCall f xs _ cells target, .call name es => do
    let (data, literal) ← StateT.lift (splitFinal es)
    let vs ← args ctx xs data
    let k ← ctx.boxed target (← args ctx cells (← captures target literal))
    ctx.call (← checkedItem f name) (vs ++ [k])
  | _, .boxIndirect f xs _ cells target, .invoke funExpr es => do
    let (data, literal) ← StateT.lift (splitFinal es)
    let callee ← ctx.operand f funExpr
    let vs ← args ctx xs data
    let k ← ctx.boxed target (← args ctx cells (← captures target literal))
    return "(" ++ callee ++ ")(" ++ withHost (vs ++ [k]) ++ ")?"
  | _, _, _ => throw "control instruction disagrees with source layout"

/-- The Rust emitter uses native Copy for the plain function-pointer ABI,
and Clone for copyable type parameters in modules that store reusable closures. -/
private def typeParams (abi : ABI) (collections : Bool) (gs : List (String × Bool)) : String :=
  if gs.isEmpty then "" else
    let params := gs.zipIdx.map fun ((_,copyBound), i) =>
      let bounds := if abi.usesClosures then
        (if copyBound || collections then ": Clone + 'static" else ": 'static")
        else if copyBound then ": Copy" else if collections then ": Clone" else ""
      s!"T{i}{bounds}"
    "<" ++ ", ".intercalate params ++ ">"

private def definition (defs : IOFront.Module) (indices : String → Option Nat) (abi : ABI) (collections : Bool)
    (p : ContLinear.Target) (fuel : Nat) (d : Definition) : Emit String := do
  let cps := (p true d.name).isSome
  let some g := p cps d.name | throw "missing lowered definition"
  let ids := d.decl.params
  unless g.slots == (if cps then ids.dropLast else ids) && ids.length == d.params.length do
    throw "invalid target parameter slots"
  let held := if cps then ids.getLast? else none
  let looped := d.generics.isEmpty && IOTailLoop.tailCalls d.name (IOCompiler.compile d.decl.body)
  let ctx : Ctx := ⟨defs,indices,abi,ids.zip d.params ++ d.locals,held,
    if looped then some d.name else none, d.nativeBody.isSome⟩
  let params := (ids.zip d.params).map fun (i,t) => s!"x{i}: {t.rust abi}"
  let name ← ctx.global d.name
  let body ← renderBody ctx fuel g.body (d.nativeBody.getD d.decl.body)
  let formals := ", ".intercalate (params ++ ["host: &mut ControlRun<'_>"])
  let result := d.result.rust abi
  let tuple := rustTuple (ids.map fun i => s!"x{i}")
  let value := "Ok(" ++ body ++ ")"
  let value := if looped then "let mut next = " ++ tuple ++ ";\n    'recur: loop { let " ++
    tuple ++ " = next; break 'recur " ++ value ++ "; }" else value
  let types := typeParams abi collections d.generics
  return s!"\nfn {name}{types}({formals}) -> std::io::Result<{result}> " ++ "{\n    " ++ value ++ "\n}\n"

inductive Artifact where
  | module | script
  deriving DecidableEq

/-- Every fresh continuation uses a boxed closure, including captureless
literals. Reusable handles in that module therefore use the Rc calling convention. -/
private def allocates : Native b → Bool
  | .boxCall .. | .boxIndirect .. => true
  | .test _ y n => allocates y || allocates n
  | .letTemp _ rhs k => allocates rhs || allocates k
  | _ => false

def render (kind : Artifact) (defs : IOFront.Module) (p : ContLinear.Target) (fuel : Nat) : Except String String := do
  let bySite := defs.mergeSort (fun a b => a.bodyOffset ≤ b.bodyOffset)
  let indices := fun n => bySite.findIdx? (·.name == n)
  let ordered := defs.mergeSort (fun a b => a.name ≤ b.name)
  let boxed := defs.hasClosures || defs.any fun d =>
    ((p false d.name).any (allocates ·.body)) || ((p true d.name).any (allocates ·.body))
  let abi := if boxed then ABI.controlClosure else ABI.controlHost
  let collections := defs.any fun d => d.listBody || d.result.usesList || d.params.any Ty.usesList
  let bodies ← (ordered.mapM (definition defs indices abi collections p fuel)).run' 0
  let numbers := if defs.usesSigned then "\nmod numbers {\n" ++ IOArtifact.numberSupport ++ "\n}\n" else ""
  let formats := if defs.usesJson then "\nmod formats {\n" ++ formatSupport ++ "\n}\n" else ""
  let support := "\nmod path_glob {\n" ++ IOArtifact.pathGlob ++ "\n}\n" ++
    "\nmod process_pipeline {\n" ++ IOArtifact.pipeline ++ "\n}\n" ++
    "\nmod everyday_io {\n" ++ IOArtifact.everydayIO ++ "\n}\n" ++
    "\nmod risp_host {\n" ++ IOArtifact.hostIO ++ "\n}\nuse risp_host::HostIo;\n" ++ IOArtifact.ioSupport
  let wrapper ← match kind with
    | .module => pure ""
    | .script => IOArtifact.scriptWrapper defs abi indices "    let host = &mut ControlRun::new(host);\n"
  return IOArtifact.prelude ++ numbers ++ formats ++ support ++ runtime ++ String.join bodies ++ wrapper

def check (kind : Artifact) (bytes : ByteArray) (rust : String) : Except String ContLinear.Module := do
  let (defs,m) ← ContFront.elaborate bytes
  let expected ← render kind defs (ContLinear.lowerModule m) (bytes.size+2)
  unless expected = rust do throw "Rust module differs from certified CPS lowering"
  return m

theorem checked {kind bytes rust m} (ok : check kind bytes rust = .ok m) :
    (∃ defs, ContFront.elaborate bytes = .ok (defs,m) ∧
      render kind defs (ContLinear.lowerModule m) (bytes.size+2) = .ok rust) ∧
    ∀ fuel name argv, ContLinear.compiled m fuel name argv = ContLinear.interpreted m fuel name argv := by
  constructor
  · cases prep : ContFront.elaborate bytes with
    | error e => simp [check,prep,bind,Except.bind] at ok
    | ok pair =>
      rcases pair with ⟨defs, m'⟩
      cases code : render kind defs (ContLinear.lowerModule m') (bytes.size+2) with
      | error e => simp [check,prep,code,bind,Except.bind] at ok
      | ok expected =>
        by_cases eq : expected = rust
        · simp [check,prep,code,eq,bind,Except.bind,pure,Except.pure] at ok
          subst m
          exact ⟨defs,rfl,eq ▸ code⟩
        · simp [check,prep,code,eq,bind,Except.bind] at ok
  · exact ContLinear.same_interactions m

/-- A successful validation binds these usage and I/O observations to both
original files, for every input and every sequence of typed host replies. -/
theorem checked_reports {kind bytes rust m} (ok : check kind bytes rust = .ok m)
    (host : IOEffects.Handler σ) (s : σ) (fuel : Nat) (name : String)
    (argv : List IOCompiler.Val) (id : Nat) (control : ContLinear.ControlObserver σ := ContLinear.passive) :
    let native := ContLinear.report host (ContLinear.compiled m fuel name argv) s control
    ContFront.prepare bytes = .ok m ∧
      native = ContLinear.report host (ContLinear.interpreted m fuel name argv) s control ∧
      ContLinear.creates id native.events ≤ 1 ∧
      ContLinear.resumes id native.events ≤ ContLinear.creates id native.events ∧
      (∀ x, native.result = some (.ok x) →
        ContLinear.resumes id native.events = ContLinear.creates id native.events) := by
  obtain ⟨⟨defs, source, _⟩, agree⟩ := checked ok
  refine ⟨?_, congrArg (fun t => ContLinear.report host t s control) (agree ..),
    ContLinear.closed_usage host (ContLinear.compiled m fuel name argv) s id control⟩
  rw [ContFront.prepare,source]
  rfl

/-- A checked module can return a reusable closure and invoke it in the same
session. Its environment, all intervening I/O and both phases' token IDs are
accounted for in the report of the actual source and emitted Rust artifact. -/
theorem checked_factory_session {kind bytes rust m} (ok : check kind bytes rust = .ok m)
    (creationDepth invocationDepth : Nat) (factory : String) (params args : List IOCompiler.Val)
    (host : IOEffects.Handler σ) (s : σ) (id : Nat)
    (control : ContLinear.ControlObserver σ := ContLinear.passive) :
    let native := ContLinear.thenDo (ContLinear.compiled m creationDepth factory params)
      (fun f => ContLinear.compiledCallback m invocationDepth f args)
    let interp := ContLinear.thenDo (ContLinear.interpreted m creationDepth factory params)
      (fun f => ContLinear.interpretedCallback m invocationDepth f args)
    (∃ defs, ContFront.elaborate bytes = .ok (defs,m) ∧
      render kind defs (ContLinear.lowerModule m) (bytes.size+2) = .ok rust) ∧
    ContLinear.report host native s control = ContLinear.report host interp s control ∧
    ContLinear.Usage id (ContLinear.report host native s control) :=
  ⟨(checked ok).1, ContLinear.factory_session m creationDepth invocationDepth factory params args host s id control⟩

#print axioms checked
#print axioms checked_reports
#print axioms checked_factory_session
#print axioms Loop.correct
end Risp.ContArtifact
