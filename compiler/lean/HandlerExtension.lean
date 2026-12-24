import HandlerArtifact
import HandlerWFCore

/-! Checked entries have a closed effect derivation for every input. The
renderer and semantics are projections of the same parsed module. The
original fragments expose two String slots for captures and arguments.
Recursive groups additionally expose all typed arguments and depths. -/
namespace Risp.HandlerGroup

/-- Every successful host reply leads to a guard-free continuation.
Host errors are terminal and never invoke such a continuation. -/
def GuardFree : DeepHandlers.Flow d n → Prop
  | .done _ => True
  | .failed _ | .cutoff | .request .. => False
  | .create _ t | .transfer _ _ t => GuardFree t
  | .ask _ next _ => ∀ r, GuardFree (next r)

end Risp.HandlerGroup

namespace Risp.HandlerExtension

/-- One executable limit for the whole family. The approximation that
reaches the limit may depend on the reply at every read or operation. -/
structure Completion (source : Nat → DeepHandlers.Flow 0 0) where
  code : DeepHandlers.Code false
  limit : HandlerWF.Approaches (DeepHandlers.execute 0 code) source

/-- A shared order of logical slot/arc tests and the measured size of
the corresponding size-change certificate. -/
structure OrderReport where
  order : List (Nat × Option (Nat × Bool))
  before : Nat
  after : Nat
  rootCount : Nat
  work : Nat
  peak : Nat
  /-- Most tests in any one independent ordering search. -/
  largest : Nat
  /-- Subsets visited, retained improvements, and success of the sparse pass. -/
  subsets : Nat
  repairs : Nat
  sparse : Bool
  /-- An exact certificate without a completed sparse table. -/
  recovered : Bool
  /-- Additional subsets visited at the first overflowing level. -/
  cutVisits : Nat
  coverVisits : Nat
  projectWork : Nat
  projectPeak : Nat
  expanded : Nat
  replay : Nat
  assignments : Bool
  extras : Nat
  /-- Visits and peak test references in the keys of a single rolling layer. -/
  rolling : Nat
  layerPeak : Nat

def OrderReport.attemptSteps (r : OrderReport) :=
  r.subsets + r.cutVisits + r.coverVisits + r.projectWork + r.expanded + r.replay + r.extras + r.rolling

def OrderReport.assignmentBudget (r : OrderReport) :=
  let n := r.order.length
  if r.assignments then n*(n-1) * 2^n else 0

/-- All finite approximations of one function in a checked call group.
The entry row is shared across every call depth and argument vector. -/
structure Family (row : EffectHandlers.Row) where
  params : List IOFront.Ty
  /-- Named function values allowed as external callback arguments. -/
  callbacks : List (String × IOFront.Ty) := []
  source : List IOCompiler.Val → Nat → DeepHandlers.Flow 0 0
  program : List IOCompiler.Val → Nat → DeepHandlers.Code false
  /-- A separate path-sensitive analysis for the termination checker.
  Its positive verdict must cover all concrete replies. -/
  checkPaths : List IOCompiler.Val → Nat → Bool
  covers : ∀ args depth, checkPaths args depth = true →
    HandlerGroup.GuardFree (source args depth)
  /-- Infer a stabilization point by well-founded descent. The result
  measures the completed tree, without assuming a call bound. -/
  derive : List IOCompiler.Val → Option Nat
  derived : ∀ args d, derive args = some d → HandlerGroup.GuardFree (source args d)
  /-- Prove descent on actual argument values without a uniform height. -/
  adaptive : ∀ args, Option (Completion (source args))
  /-- Only force the uncapped search when explicitly requested. Every
  successful report witnesses termination for all entry arguments. -/
  ordering : Thunk (Option { _report : OrderReport // ∀ args, (adaptive args).isSome = true })
  correct : ∀ args depth, DeepHandlers.execute 0 (program args depth) = source args depth
  admits : ∀ args depth, DeepHandlers.Admits row (program args depth)
  refines : ∀ args a b, a ≤ b → HandlerRecursion.Refines (source args a) (source args b)

structure Entry where
  name : String
  stage : Nat := 0
  /-- Legacy traces have at most one String argument at stage zero.
  Recursive traces use the full parameter list in `family`. -/
  takesArgument : Bool := false
  /-- Direct meaning of the original clause or callback, before the stack
  implementation and any closure unpacking. -/
  source : String → String → DeepHandlers.Flow 0 0
  program : String → String → DeepHandlers.Code false
  correspondence : ∀ a b, DeepHandlers.execute 0 (program a b) = source a b
  row : EffectHandlers.Row
  admits : ∀ a b, DeepHandlers.Admits row (program a b)
  closed : EffectHandlers.Closed row
  family : Option (Family row) := none

structure CheckedModule where
  entries : List Entry
  render : HandlerArtifact.Artifact → Except String String

def readForms (src : ByteArray) : Except String (List IOReader.Tree) := do
  let some text := String.fromUTF8? src | throw "invalid UTF-8"
  IOReader.readStringWith text true HandlerArtifact.qualified

def stringLit (s : String) : Except String String :=
  IOArtifact.renderLocal .controlClosure [] (.lit (.str s))

/- The extended fragments all use a single operation slot and the same
closure ABI. Keep the target names, capture order and temporaries in one
place, independently of the compiler's implementation. -/
abbrev Emit := StateT Nat (Except String)

def temp : Emit String := do
  let i ← get
  set (i + 1)
  return s!"tmp{i}"

def hostCall (op method : String) (site : Nat) (args : List String) : Emit String := do
  let mut bindings := ""
  let mut actuals := []
  for arg in args do
    let tmp ← temp
    bindings := bindings ++ s!"let {tmp} = {arg}; "
    actuals := actuals ++ ["&" ++ tmp]
  let call := s!"risp_io(host.io.{method}({", ".intercalate actuals}), \"{op}\", {site})?"
  if args.isEmpty then return call
  return "{ " ++ bindings ++ call ++ " }"

def closure (ty : String) (id arity : Nat) (captures : List String) : Emit String := do
  let tmp ← temp
  let mut bindings := ""
  let mut call := s!"g{id}"
  if !captures.isEmpty then
    for (arg,i) in captures.zipIdx do
      bindings := bindings ++ s!"let c{i} = {arg}; "
    let formal := (List.range arity).map (fun i => s!"a{i}") ++ ["host"]
    let actual := (List.range captures.length).map (fun i => s!"c{i}.clone()") ++ formal
    call := "move |" ++ ", ".intercalate formal ++ "| " ++ call ++ "(" ++ ", ".intercalate actual ++ ")"
  return "{ " ++ bindings ++ s!"let {tmp}: {ty} = std::rc::Rc::new({call}); {tmp}" ++ " }"

def slotFrame (handlerTy : String) (deferred : Bool) : String :=
  "\n#[derive(Default)]\nstruct HandlerFrame {\n    outer: Option<std::rc::Rc<HandlerFrame>>,\n" ++
    (if deferred then "    after: Option<Answers>,\n" else "") ++
    "    op0: Option<" ++ handlerTy ++ ">,\n}\n"

def callbackType : IOReader.Tree → Bool
  | .group [.atom "Fn" _, .group [.atom "String" _] _, .atom "Unit" _] _ => true
  | _ => false

def callbackOperation (t : IOReader.Tree) : Except String (String × String) := do
  let .group [.atom "effect" _, .atom family _,
      .group [.atom op _, .group [input] _, result] _] _ := t
    | throw "expected a single callback operation"
  unless HandlerArtifact.validBinder family && LastUse.Front.identifier op &&
      callbackType input && callbackType result do
    throw "expected (op ((Fn (String) Unit)) (Fn (String) Unit))"
  return (family, family ++ "." ++ op)

def scriptWrapper (mainId : Nat) (hasPath : Bool := false) : Except String String :=
  let signature : IOFront.Definition := {
    name := "main", params := if hasPath then [.str] else [], result := .unit
    decl := ⟨[],.lit .unit⟩, bodyOffset := 0, isPublic := true }
  IOArtifact.scriptWrapper [signature] .controlClosure (fun _ => some mainId)
    "    let host = &mut ControlRun::new(host);\n"

/- Independent specification. Do not load the emitter's templates at
validation time. Changing dispatch, unwinding or registration must fail
the byte comparison even when all of the generated functions agree. -/
def deepRuntime := r#"
// Handler frames belong to one invocation. A clause executes outside its
// matching handle, so even a request for the same operation can delegate.
// Answer types vary between dynamic installations of the same operation.
// Erase the stack at dispatch and recover its type at its own delimiter.
type Answers = std::rc::Rc<dyn std::any::Any>;
type Actions<T> = std::cell::RefCell<Vec<std::rc::Rc<dyn Fn(T, &mut ControlRun<'_>) -> std::io::Result<T>>>>;

struct ControlRun<'a> {
    io: &'a mut dyn HostIo,
    next: u64,
    pending: Option<Answers>,
    active: Option<std::rc::Rc<HandlerFrame>>,
}

impl<'a> ControlRun<'a> {
    fn new(io: &'a mut dyn HostIo) -> Self {
        Self { io, next: 0, active: None, pending: None }
    }

    fn defer<T: 'static>(
        &mut self,
        action: std::rc::Rc<dyn Fn(T, &mut ControlRun<'_>) -> std::io::Result<T>>,
    ) -> std::io::Result<()> {
        let actions = self.pending.as_deref()
            .and_then(|slot| slot.downcast_ref::<Actions<T>>())
            .ok_or_else(|| std::io::Error::other("missing or incompatible handler answer"))?;
        actions.borrow_mut().push(action);
        Ok(())
    }

    fn handle<T: 'static>(
        &mut self,
        mut frame: HandlerFrame,
        body: impl FnOnce(&mut Self) -> std::io::Result<T>,
    ) -> std::io::Result<T> {
        let outer = self.active.take();
        let actions = std::rc::Rc::new(Actions::<T>::default());
        frame.after = Some(actions.clone());
        frame.outer = outer.clone();
        self.active = Some(std::rc::Rc::new(frame));
        let result = body(self);
        self.active = outer;
        let mut answer = result?;
        // No borrow is live across a user call. A failed action skips the rest.
        loop {
            let action = actions.borrow_mut().pop();
            let Some(action) = action else { return Ok(answer) };
            answer = action(answer, self)?;
        }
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
                let actions = frame.after.clone();
                let k = Continuation::new(|value, _| Ok(value), self)?;
                let suspended = std::mem::replace(&mut self.active, outer);
                let pending = std::mem::replace(&mut self.pending, actions);
                let result = clause(handler, k, self);
                self.pending = pending;
                self.active = suspended;
                return result;
            }
            cursor = frame.outer.as_deref();
        }
        Err(std::io::Error::other(format!("unhandled operation {name}")))
    }
}
"# ++ HandlerArtifact.continuationRuntime

end Risp.HandlerExtension
