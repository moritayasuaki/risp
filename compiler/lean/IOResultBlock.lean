import IORows

/-! Short-circuit blocks with effectful checked bindings. A step may read or write
before producing a success or a diagnostic. Host failures and fuel exhaustion are
separate constructors of the enclosing interaction tree. -/
namespace Risp.IOResultBlock
open IOEffects IORows IOCompiler.Observation

abbrev Step (σ : Type) := σ → Tree (Except String σ)

/-- The evaluator installs the success binding and moves on, or discards its
pending block tasks and passes the diagnostic to the enclosing expression. -/
def interpret (finish : σ → Tree (Except String α)) : List (Step σ) → σ → Tree (Except String α)
  | [], s => finish s
  | step :: rest, s => (step s).bind fun
    | .error msg => .done (.error msg)
    | .ok next => interpret finish rest next

/-- The emitted block carries its bound values on the live edge. A labelled
break carries a String and bypasses every remaining user expression. -/
inductive Edge (σ : Type) where
  | live (env : σ)
  | exitBlock (diagnostic : String)

def enter : Except String σ → Edge σ
  | .ok s => .live s
  | .error e => .exitBlock e

def emitStep (step : Step σ) : Edge σ → Tree (Edge σ)
  | .exitBlock msg => .done (.exitBlock msg)
  | .live s => (step s).bind fun result => .done (enter result)

def emit (finish : σ → Tree (Except String α)) : List (Step σ) → Edge σ → Tree (Except String α)
  | [], .live s => finish s
  | [], .exitBlock e => .done (.error e)
  | step :: rest, edge => (emitStep step edge).bind (emit finish rest)

@[simp] theorem break_skips_suffix (finish : σ → Tree (Except String α))
    (rest : List (Step σ)) (msg : String) : emit finish rest (.exitBlock msg) = .done (.error msg) := by
  induction rest with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem block_correct (finish : σ → Tree (Except String α)) (steps : List (Step σ)) (s : σ) :
    emit finish steps (.live s) = interpret finish steps s := by
  induction steps generalizing s with
  | nil => rfl
  | cons step rest ih =>
    simp only [emit, emitStep, Tree.bind_assoc, Tree.bind_done, interpret]
    congr 1
    funext r
    cases r with
    | error e => exact break_skips_suffix _ _ _
    | ok s => exact ih s

theorem block_within (row : Row) (finish : σ → Tree (Except String α)) (steps : List (Step σ))
    (last : ∀ s, Within row (finish s))
    (checked : ∀ step ∈ steps, ∀ s, Within row (step s)) (s : σ) :
    Within row (interpret finish steps s) := by
  induction steps generalizing s with
  | nil => exact last s
  | cons step rest ih =>
    apply bounds_bind (checked step List.mem_cons_self s)
    intro r _
    cases r with
    | error => trivial
    | ok next => exact ih (fun f mem => checked f (List.mem_cons_of_mem _ mem)) next

theorem observations (row : Row) (finish : σ → Tree (Except String α)) (steps : List (Step σ))
    (last : ∀ s, Within row (finish s)) (checked : ∀ step ∈ steps, ∀ s, Within row (step s))
    (s : σ) (host : Handler ω) (world : ω) :
    let vm := observe host (interpret finish steps s) world
    let native := observe host (emit finish steps (.live s)) world
    native = vm ∧ (∀ event ∈ vm.events, event.request.effect ∈ row) ∧
      (∀ event ∈ native.events, event.request.effect ∈ row) := by
  dsimp only
  rw [block_correct, and_self]
  exact ⟨rfl, events_within _ _ _ (block_within row finish steps last checked s)⟩

/-- Matching a result only evaluates one arm. The operand may supply a
different postcondition to the two arms, including a latent callback contract. -/
theorem match_bounds (input success errRow : Row) (src : Tree (Except String α)) (good : α → Tree β)
    (bad : String → Tree β) (p : Except String α → Prop) (out : β → Prop)
    (read : Bounds input p src)
    (ok : ∀ v, p (.ok v) → Bounds success out (good v))
    (err : ∀ msg, p (.error msg) → Bounds errRow out (bad msg)) :
    Bounds (input ++ success ++ errRow) out
      (src.bind fun | .ok v => good v | .error msg => bad msg) := by
  apply bounds_bind (widen (by simp) (fun _ h => h) _ read)
  intro r h
  cases r with
  | ok v => exact widen (by simp) (fun _ h => h) _ (ok v h)
  | error e => exact widen (by simp) (fun _ h => h) _ (err e h)

theorem failure_keeps_prior_effects (finish : σ → Tree (Except String α)) (step : Step σ)
    (rest : List (Step σ)) (s : σ) (host : Handler ω) (before after : ω) (message : String)
    (failure : run host (step s) before = (.ok (.error message), after)) :
    run host (interpret finish (step :: rest) s) before = (.ok (.error message), after) := by
  simp [interpret, run_bind, failure, run]

end Risp.IOResultBlock
