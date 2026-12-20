import HandlerGroupTotal

/-!
Default termination checking can yield a uniform height or an executable
well-founded limit. The same proof object chooses the code for a full
trace. Both choices are tied to the exact source and emitted bytes.
-/
namespace Risp.HandlerGroup
open DeepHandlers (execute report)
open HandlerExtension (Family Completion)
open IOCompiler (Val)

inductive Strategy {row} (f : Family row) (args : List Val) where
  | uniform (d : Nat) (ok : Evidence f args d)
  | adaptive (proof : Completion (f.source args))

def automatic {row} (f : Family row) (args : List Val) : Option (Strategy f args) :=
  match found : f.derive args with
  | some d => some (.uniform d (.inl found))
  | none => (f.adaptive args).map .adaptive

def Strategy.code {row} {f : Family row} {args : List Val} : Strategy f args → DeepHandlers.Code false
  | .uniform d _ => f.program args d
  | .adaptive proof => proof.code

/-- Only the approximation witnessing this particular run is existential.
The well-founded code is fixed before choosing a host or initial state. -/
theorem Strategy.finished {row} {f : Family row} {args : List Val} (strategy : Strategy f args)
    (host : IOEffects.Handler σ) (s : σ) (control : ContLinear.ControlObserver σ) :
    let r := report host (execute 0 strategy.code) s control
    r.result ≠ none ∧ ∃ k, report host (f.source args k) s control = r := by
  cases strategy with
  | uniform d h =>
    simp only [code, f.correct]
    exact ⟨(certified_guard_free f args d h).1.total.observe host [] 0 s control,d,rfl⟩
  | adaptive p =>
    exact ⟨p.limit.total.observe host [] 0 s control,p.limit.observe host [] 0 s control⟩

structure CheckedRun (src rust : ByteArray) (name : String) where
  checked : HandlerExtension.CheckedModule
  entry : HandlerExtension.Entry
  args : List Val
  bytes : HandlerValidation.check .module src rust = .ok checked
  selected : HandlerValidation.lookup checked name 0 = .ok entry
  available : entry.family.isSome = true
  strategy : Strategy (entry.family.get available) args

def certify (src rust : ByteArray) (name : String) (requested : Option Nat)
    (decode : ∀ {row}, Family row → Except String (List Val)) :
    Except String (CheckedRun src rust name) := do
  match bytes : HandlerValidation.check .module src rust with
  | .error msg => throw msg
  | .ok m =>
    match selected : HandlerValidation.lookup m name 0 with
    | .error msg => throw msg
    | .ok e =>
      if available : e.family.isSome then
        let f := e.family.get available
        let args ← decode f
        match requested with
        | none =>
          let some strategy := automatic f args
            | throw "termination not established (no strict descent or a reachable guard failure)"
          return ⟨m,e,args,bytes,selected,available,strategy⟩
        | some d =>
          if ok : terminates f args d then
            return ⟨m,e,args,bytes,selected,available,.uniform d (.inr ok)⟩
          else throw "termination not established (requested depth or a reachable guard failure)"
      else throw "termination check requires a recursive group"

/-- For each input there is one completed report. Every sufficiently
deep source or compiled observation agrees, and even shallower ones
agree whenever they finish. This includes the full host and token trace. -/
theorem CheckedRun.all_inputs {src rust name} (c : CheckedRun src rust name)
    (host : IOEffects.Handler σ) (s : σ) (control : ContLinear.ControlObserver σ) :
    let f := c.entry.family.get c.available
    let direct := fun d => report host (f.source c.args d) s control
    let compiled := fun d => report host (execute 0 (f.program c.args d)) s control
    let r := report host (execute 0 c.strategy.code) s control
    r.result ≠ none ∧
      (∃ k, ∀ d ≥ k, direct d = r ∧ compiled d = r) ∧
      (∀ q, Completes direct q ∨ Completes compiled q → q = r) ∧
      (∀ id, ContLinear.Usage id r) ∧
      (∀ q site reply, ContLinear.Event.host q site reply ∈ r.events →
        q.effect ∈ HandlerValidation.hosts c.entry) := by
  intro f direct compiled r
  obtain ⟨done,k,same⟩ := c.strategy.finished host s control
  obtain ⟨_,_,_,_,agree⟩ :=
    HandlerValidation.checked_recursive c.bytes c.selected c.available c.args host s control
  have left : direct k = r := same
  have right : compiled k = r := (congrFun agree.equal k).symm.trans left
  have dl : (direct k).result ≠ none := left.symm ▸ done
  have dr : (compiled k).result ≠ none := right.symm ▸ done
  refine ⟨done,⟨k,?_⟩,?_,?_,?_⟩
  · intro d le
    have fixed := ((agree.stable le).2 dl).symm.trans left
    exact ⟨(congrFun agree.equal d).trans fixed,fixed⟩
  · rintro q (⟨complete,d,rfl⟩ | ⟨complete,d,rfl⟩)
    · exact (agree.unique (a := d) (b := k) complete dr).trans right
    · exact (agree.unique (a := k) (b := d) dl complete).symm.trans left
  · rw [← right]
    exact agree.usage k
  · rw [← right]
    exact (agree.safe _ (.inr ⟨k,List.prefix_refl _⟩)).1

/-- Initial files, arbitrary stdin, signal schedules and faults are
part of the same world. Outputs include bytes written before a failure. -/
theorem CheckedRun.world {src rust name} (c : CheckedRun src rust name)
    (w : HostEffects.World) :
    let f := c.entry.family.get c.available
    let t := report HostEffects.handle (execute 0 c.strategy.code) w
    ∃ k, ∀ d ≥ k,
      let i := report HostEffects.handle (f.source c.args d) w
      i.result ≠ none ∧ i.result = t.result ∧ i.events = t.events ∧ i.nextId = t.nextId ∧
      i.state.stdout = t.state.stdout ∧ i.state.stderr = t.state.stderr ∧
      i.state.stdin = t.state.stdin ∧ i.state.files = t.state.files ∧ i.state = t.state := by
  intro f t
  obtain ⟨done,⟨k,fixed⟩,_⟩ := c.all_inputs HostEffects.handle w ContLinear.passive
  refine ⟨k,fun d le => ?_⟩
  intro i
  have eq : i = t := (fixed d le).1
  rw [eq]
  exact ⟨done,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- An uncapped ordering report comes from the family stored in the
validated entry. No separately supplied graphs or argument samples. -/
structure CheckedOrdering (src rust : ByteArray) (name : String) where
  checked : HandlerExtension.CheckedModule
  entry : HandlerExtension.Entry
  bytes : HandlerValidation.check .module src rust = .ok checked
  selected : HandlerValidation.lookup checked name 0 = .ok entry
  available : entry.family.isSome = true
  evidence : { _report : HandlerExtension.OrderReport //
    ∀ args, ((entry.family.get available).adaptive args).isSome = true }
  found : (entry.family.get available).ordering.get = some evidence

def optimalOrder (src rust : ByteArray) (name : String) :
    Except String (CheckedOrdering src rust name) := do
  match bytes : HandlerValidation.check .module src rust with
  | .error msg => throw msg
  | .ok m =>
    match selected : HandlerValidation.lookup m name 0 with
    | .error msg => throw msg
    | .ok e =>
      if available : e.family.isSome then
        match found : (e.family.get available).ordering.get with
        | none => throw "termination not established by size-change analysis"
        | some witness => return ⟨m,e,bytes,selected,available,witness,found⟩
      else throw "optimal ordering requires a recursive group"

/-- The CLI result suffices to choose a strategy for any arguments.
The host, initial state and control observer are universally quantified
*after* selection. The report includes every resumption, request and reply. -/
theorem CheckedOrdering.all_inputs {src rust name} (c : CheckedOrdering src rust name)
    (args : List Val) :
    let f := c.entry.family.get c.available
    ∃ strategy, automatic f args = some strategy ∧
      ∀ {σ : Type} (host : IOEffects.Handler σ) (s : σ) (control : ContLinear.ControlObserver σ),
        let r := report host (execute 0 strategy.code) s control
        r.result ≠ none ∧ (∀ id, ContLinear.Usage id r) ∧
        ∃ k, ∀ d ≥ k, report host (f.source args d) s control = r ∧
          report host (execute 0 (f.program args d)) s control = r := by
  intro f
  have success : (automatic f args).isSome = true := by
    unfold automatic
    split
    · rfl
    · rw [Option.isSome_map]
      exact c.evidence.property args
  obtain ⟨strategy,hit⟩ := Option.isSome_iff_exists.mp success
  refine ⟨strategy,hit,?_⟩
  intro σ host s control
  let run : CheckedRun src rust name :=
    ⟨c.checked,c.entry,args,c.bytes,c.selected,c.available,strategy⟩
  obtain ⟨done,agree,_,usage,_⟩ := run.all_inputs host s control
  exact ⟨done,usage,agree⟩

#print axioms optimalOrder
#print axioms CheckedOrdering.all_inputs
#print axioms CheckedRun.all_inputs
#print axioms CheckedRun.world
end Risp.HandlerGroup
