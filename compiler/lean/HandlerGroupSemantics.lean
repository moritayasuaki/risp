import HandlerGroupRows
import HandlerGroupRender
import HandlerComposition

/-! From the parsed function bodies to effect-indexed lexical terms.
Calls are keyed by the callee and its actual arguments. Neither row
elaboration nor validation unfolds a call. The semantic equations
are instantiated at arbitrary depth only when observing a program. -/
namespace Risp.HandlerGroup
open IOCompiler (Val)
open IOFront (Ty)
open EffectHandlers (Row Closed Label)
open HandlerComposition (Term Group lowerGroup unfoldGroup)

abbrev Apply := Val → List Val → Option Call
abbrev Locals := Nat → Option Val
abbrev Instance := Key × List Val
def signatures (ρ : Env) (i : Instance) : Row := ρ i.1
abbrev Body (ρ : Env) := Term (signatures ρ)

def prim (ρ : Env) (site : Nat) : (op : Op) → List Val → Body ρ op.effects
  | .add, [.word x, .word y] => .ret (.word (x + y))
  | .isZero, [.word x] => .ret (.boolean (x == 0))
  | .format, [.word x] => .ret (.str (toString x))
  | .concat, [.str s, .str t] => .ret (.str (s ++ t))
  | .equal, [.str s, .str t] => .ret (.boolean (s == t))
  | .print, [.str s] => .ask (.print s) (fun _ => .unit) site
  | .eprint, [.str s] => .ask (.eprint s) (fun _ => .unit) site
  | .writeFile, [.str p, .str s] => .ask (.writeFile p s) (fun _ => .unit) site
  | .readFile, [.str p] => .ask (.readFile p) .str site
  | .readLine, [] => .ask .readLine .str site
  | .signalPending, [] => .ask .signalPending .boolean site
  | .tail, [.str s] => .ret (.str (stringTail s))
  | _, _ => .widen (.fail "invalid primitive arguments") (List.nil_subset _)

def captureValues (env : Locals) (caps : List (Nat × Ty)) :=
  caps.mapM fun (i,_) => env i

def abort (reason : String) : Body ρ r :=
  .widen (.fail reason) (List.nil_subset _)

/-- The lifted action takes a raw answer. A source let, when present,
binds that same value in the next local slot. Neither slot holds a token. -/
def deferred (applyFn : Apply) (frame answer : Val) : Option (List Val) :=
  (applyFn frame [answer,answer]).map Prod.snd

theorem deferred_captures (saved : List Val) (answer : Val) :
    let frame := IOCompiler.packClosure "#after" saved
    deferred stackApply frame answer = some (saved ++ [answer,answer]) ∧
    deferred lexicalApply frame answer = some (saved ++ [answer,answer]) := by
  simp only [deferred, ← unpack_equivalent, unpack_captures, Option.map_some, and_self]

structure Actions (ρ : Env) (rows : Row × Row) where
  site : Nat
  start : List Val → Body ρ rows.1
  finish : Val → Val → Body ρ rows.2

def replyOf : Val → Val
  | .pair v _ => v
  | _ => .unit

/-- The clause's transfer supplies the operation result. Its answer
transformer receives the answer of the entire delimited computation.
The private saved frame is distinct from both values. -/
def action (applyFn : Apply) (outer : Locals) (site : Nat)
    (caps saved : List (Nat × Ty)) (before : Locals → Body ρ pre)
    (reply : Locals → Body ρ r) (after : Locals → Val → Body ρ post) :
    Actions ρ (pre ++ r,post) where
  site := site
  start args :=
    match captureValues outer caps with
    | none => abort "missing handler capture"
    | some captured =>
      let locals : Locals := fun i => (captured ++ args)[i]?
      match captureValues locals saved with
      | none => abort "missing deferred capture"
      | some values =>
        .letIn (before locals) fun _ =>
          .widen (.letIn (reply locals) fun v =>
            .ret (.pair v (IOCompiler.packClosure "#after" values))) (by simp)
  finish value answer :=
    match value with
    | .pair _ frame =>
      match deferred applyFn frame answer with
      | none => abort "invalid deferred action"
      | some vs => after (fun i => vs[i]?) answer
    | _ => abort "missing clause result"

/-- All siblings use a single scope. Both sides of resume run outside it. -/
def scope (t : Body ρ inner) (arms : List Arm)
    {rs : ArmRows} (clauses : (key : String) → Actions ρ (rs key)) :
    Body ρ (mask arms inner rs) :=
  .scope (handles arms) (.widen t (dedup _))
    (pre := fun key => (rs key).1) (post := fun key => (rs key).2)
    (fun key args => (clauses key).start args)
    (fun key _ result => ((clauses key).site,replyOf result))
    (fun key _ => (clauses key).finish)

private theorem covered {choices : Uses} {name} (h : name ∈ choices.value)
    (s : Flow) (ops : List Uses) :
    (name,s.saved name ++ ops.map Uses.value) ∈ s.indirect choices ops :=
  List.mem_map.mpr ⟨name,h,rfl⟩

def dispatch (s : Flow) (applyFn : Apply) (ρ : Env) (choices : Uses) (operands : List Uses)
    (fn : Val) (args : List Val) : Body ρ (invocation (s.indirect choices operands) ρ) :=
  match applyFn fn args with
  | some (name,vs) =>
    if h : name ∈ choices.value then
      .widen (.call ((name,s.saved name ++ operands.map Uses.value),vs))
        (target_row (covered h s operands) ρ)
    else abort "callback outside call site"
  | none => abort "expected callback"

theorem dispatch_packed {choices : Uses} {name} (hit : name ∈ choices.value)
    (s : Flow) (ops : List Uses) (ρ : Env) (saved args : List Val) :
    dispatch s stackApply ρ choices ops (IOCompiler.packClosure name saved) args =
      .widen (.call ((name,s.saved name ++ ops.map Uses.value),saved ++ args))
        (target_row (covered hit s ops) ρ) := by
  simp only [dispatch, unpack_captures, dif_pos hit]

/-- Keep the effect index and selected action in the same Boolean case.
Only the selected branch builds a clause. -/
def chooseAction {ρ x y} (test : Bool) (yes : Unit → Actions ρ x)
    (no : Unit → Actions ρ y) : Actions ρ (if test then x else y) :=
  match test with
  | true => yes ()
  | false => no ()

mutual
  def elaborate (s : Flow) (c : Context) (applyFn : Apply) (ρ : Env) (locals : Locals) : (e : Expr) → Body ρ (infer s c ρ e)
    | .lit v => .ret v
    | .localVar i => match locals i with
      | some v => .ret v
      | none => .fail "missing local"
    | .op kind site xs => arguments s c applyFn ρ locals xs (prim ρ site kind)
    | .call name _ xs =>
      arguments s c applyFn ρ locals xs (fun vs => .call (directKey s c name xs,vs))
    | .fnVal name _ _ => .ret (.fnVal name)
    | .lambda site captures _ _ _ =>
      match captureValues locals captures with
      | none => .fail "missing capture"
      | some saved => .ret (IOCompiler.packClosure (lambdaName site) saved)
    | .invoke _ f xs =>
      .letIn (elaborate s c applyFn ρ locals f) fun fn =>
        arguments s c applyFn ρ locals xs
          (dispatch s applyFn ρ (flow s c f) (flowList s c xs) fn)
    | .branch test yes no =>
      .letIn (elaborate s c applyFn ρ locals test) fun v =>
        match v with
        | .boolean true => .widen (elaborate s c applyFn ρ locals yes) (List.subset_append_left ..)
        | .boolean false => .widen (elaborate s c applyFn ρ locals no) (List.subset_append_right ..)
        | _ => .widen (.fail "expected Bool") (List.nil_subset _)
    | .letIn i _ value rest =>
      .letIn (elaborate s c applyFn ρ locals value) fun v =>
        elaborate s (assign c i (flow s c value).value) applyFn ρ
          (fun j => if i == j then some v else locals j) rest
    | .block xs => sequence s c applyFn ρ locals .unit xs
    | .perform site op xs =>
      arguments s c applyFn ρ locals xs fun vs => .perform site op.key vs
    | .handle body arms answer =>
      scope (elaborate s c applyFn ρ locals body) arms
        (elaborateArms s c applyFn ρ locals answer arms)

  def elaborateArms (s : Flow) (c : Context) (applyFn : Apply)
      (ρ : Env) (locals : Locals) (answer : Ty) :
      (arms : List Arm) → (k : String) → Actions ρ (inferArms s c ρ answer arms k)
    | [], _ => ⟨0, fun _ => .fail "unknown operation", fun _ _ => .fail "unknown operation"⟩
    | .mk op site pre reply post caps saved :: more, k =>
      let env := armEnv s c op caps
      chooseAction (k == op.key)
        (fun _ => action applyFn locals site caps saved
          (fun vs => sequence s env applyFn ρ vs .unit pre)
          (fun vs => elaborate s env applyFn ρ vs reply)
          (fun vs answerValue => sequence s (afterEnv s env saved site)
            applyFn ρ vs answerValue post))
        (fun _ => elaborateArms s c applyFn ρ locals answer more k)

  def sequence (s : Flow) (c : Context) (applyFn : Apply) (ρ : Env) (locals : Locals) (last : Val) :
      (xs : List Expr) → Body ρ (inferList s c ρ xs)
    | [] => .ret last
    | x :: xs => .letIn (elaborate s c applyFn ρ locals x) fun v => sequence s c applyFn ρ locals v xs

  /-- Evaluate the argument expressions once, from left to right, before
  dispatch. The callee row is appended once, regardless of arity. -/
  def arguments (s : Flow) (c : Context) (applyFn : Apply) (ρ : Env) (locals : Locals) {r : Row} :
      (xs : List Expr) → (List Val → Body ρ r) → Body ρ (inferList s c ρ xs ++ r)
    | [], k => k []
    | x :: xs, k =>
      .widen (.letIn (elaborate s c applyFn ρ locals x) fun v => arguments s c applyFn ρ locals xs (fun vs => k (v::vs)))
        (by simp [inferList])
end

/-- Type parameters have been checked at instantiation. The calling
convention erases them while retaining concrete function identities. -/
def accepts : List Ty → List Val → Bool
  | [], [] => true
  | .str :: ts, .str _ :: vs | .unit :: ts, .unit :: vs
  | .word :: ts, .word _ :: vs | .boolean :: ts, .boolean _ :: vs
  | .param .. :: ts, _ :: vs => accepts ts vs
  | .fnTy .. :: ts, f :: vs => (lexicalClosure f).isSome && accepts ts vs
  | _, _ => false

variable {m : Module}

def Solution.withResolver (sol : Solution m) (applyFn : Apply) (resolve : String → Option Defn)
    (valid : ∀ name, resolve name = m.functions.find? (·.name == name)) :
    Group (signatures sol.rows) :=
  fun (k,vs) =>
    match h : resolve k.1 with
    | none => abort "unknown function"
    | some d =>
      if ready : k ∈ sol.analysis.data.keys then
        if accepts d.params vs then
          .widen (elaborate sol.analysis.data (context k.2) applyFn sol.rows (fun i => vs[i]?) d.body)
            (by
              have bound := sol.valid k ready
              rw [valid] at h
              rw [required,h] at bound
              exact bound)
        else abort "invalid function arguments"
      else abort "call outside checked contexts"

def Solution.lexical (sol : Solution m) : Group (signatures sol.rows) :=
  sol.withResolver lexicalApply (fun name => m.functions.find? (·.name == name)) (fun _ => rfl)

/-- Resolve every call, including recursion in a deferred clause, through
the numeric global IDs assigned by the independent renderer. -/
def Solution.linked (sol : Solution m) : Group (signatures sol.rows) :=
  sol.withResolver stackApply (fun name => (globalId m name).bind (globalBody m)) (global_correct m)

theorem Solution.linked_eq (sol : Solution m) : sol.linked = sol.lexical := by
  have unpack : stackApply = lexicalApply := funext fun f => funext (unpack_equivalent f)
  have unique : ∀ (resolve : String → Option Defn)
      (ok : ∀ name, resolve name = m.functions.find? (·.name == name)),
      sol.withResolver stackApply resolve ok = sol.lexical := by
    intro resolve ok
    have eq : resolve = fun name => m.functions.find? (·.name == name) := funext ok
    subst resolve
    rw [unpack]
    rfl
  exact unique _ _

/-- This also applies to open functions. The surrounding stack can have
intervening handlers, live continuations and already deferred work. -/
theorem Solution.call_correct (sol : Solution m) (key : Key) (vs : List Val)
    (depth : Nat) (stack : DeepHandlers.Stack out n) :
    DeepHandlers.run stack (DeepHandlers.execute n
      (HandlerRecursion.compile (lowerGroup sol.linked) depth (key,vs))) =
    DeepHandlers.run stack (unfoldGroup sol.lexical depth (key,vs) n) := by
  rw [sol.linked_eq]
  exact HandlerComposition.in_context _ _ _ _

/-- Calling a packed callback in an arbitrary stack runs its lexical
definition on precisely the captured values and explicit arguments.
The callee must belong to the flow set for this particular operand.
The row includes the callee in its captured and explicit argument context. -/
theorem Solution.invoke_correct (sol : Solution m) {choices : Uses} {name}
    (hit : name ∈ choices.value) (ops : List Uses)
    (saved args : List Val) (depth : Nat) (stack : DeepHandlers.Stack out n) :
    let fn := IOCompiler.packClosure name saved
    let term := dispatch sol.analysis.data stackApply sol.rows choices ops fn args
    let key := (name,sol.analysis.data.saved name ++ ops.map Uses.value)
    let calls := HandlerRecursion.compile (lowerGroup sol.linked) depth
    DeepHandlers.run stack (DeepHandlers.execute n
      (HandlerRecursion.inlineCalls calls (HandlerComposition.compile term .done))) =
    DeepHandlers.run stack (unfoldGroup sol.lexical depth (key,saved ++ args) n) := by
  intro fn term key calls
  unfold calls term fn
  have step : ∀ i k, DeepHandlers.interpret k
      (HandlerRecursion.compile (lowerGroup sol.linked) depth i) =
      unfoldGroup sol.lexical depth i k := by
    intro i k
    rw [← DeepHandlers.lowering_correct, sol.linked_eq,
      HandlerRecursion.recursive_lowering, HandlerComposition.lexical_unfolding]
  rw [DeepHandlers.lowering_correct, HandlerRecursion.inline_correct step,
    HandlerComposition.lower_correct, dispatch_packed hit]
  simp only [HandlerComposition.direct]
  cases depth with
  | zero => rfl
  | succ k =>
    exact congrArg (DeepHandlers.run stack)
      (HandlerComposition.ordinary (unfoldGroup sol.lexical k)
        (sol.lexical (key, saved ++ args)) n)

#print axioms deferred_captures
#print axioms dispatch_packed
#print axioms Solution.linked_eq
#print axioms Solution.call_correct
#print axioms Solution.invoke_correct
end Risp.HandlerGroup
