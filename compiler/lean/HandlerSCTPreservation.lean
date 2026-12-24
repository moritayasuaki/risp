import HandlerInputCheck

/-!
Dynamic sifting and component-wise exact ordering change the representation during inference.
The automatic checker still chooses the same strategy, including its
executable code, before any host or control observer is supplied.
-/
namespace Risp.HandlerGroup.SizeChange
open DeepHandlers (execute report)

variable {m : Module} (sol : Solution m) (args : List IOCompiler.Val)

/-- Keep the uniform check and use the reference procedure on fallback.
The interpreter, compiler and entry arguments are shared. -/
def referenceAutomatic : Option (Strategy sol.family args) :=
  match found : sol.family.derive args with
  | some d => some (.uniform d (.inl found))
  | none => (InputRank.referenceComplete sol args).map .adaptive

/-- This also preserves rejection and the depth of a uniform certificate. -/
theorem automatic_eq_reference :
    automatic sol.family args = referenceAutomatic sol args := by
  have eq : sol.family.adaptive args = InputRank.referenceComplete sol args :=
    InputRank.complete_eq_reference sol args
  unfold automatic referenceAutomatic
  rw [eq]
  split <;> split <;> grind

/-- A reference success selects exactly the same code after optimization.
Every sufficiently deep interpreter and compiled observation agrees with
the entire completed report, including control events and host replies. -/
theorem all_inputs {strategy : Strategy sol.family args}
    (found : referenceAutomatic sol args = some strategy)
    (host : IOEffects.Handler σ) (s : σ) (control : ContLinear.ControlObserver σ) :
    automatic sol.family args = some strategy ∧
    let t := report host (execute 0 strategy.code) s control
    t.result ≠ none ∧ (∀ id, ContLinear.Usage id t) ∧
      ∃ k, ∀ d ≥ k,
        report host (sol.family.source args d) s control = t ∧
        report host (execute 0 (sol.family.program args d)) s control = t := by
  refine ⟨(automatic_eq_reference sol args).trans found, ?_⟩
  intro t
  obtain ⟨done,k,same⟩ := strategy.finished host s control
  refine ⟨done, fun id => DeepHandlers.closed_usage host _ s id control, k, ?_⟩
  intro d le
  have fixed := (sol.family.refines args k d le).observe host [] 0 s control
  have total : (report host (sol.family.source args k) s control).result ≠ none :=
    same.symm ▸ done
  have stable := (fixed.2 total).symm.trans same
  rw [sol.family.correct]
  exact ⟨stable,stable⟩

/-- Start from a successful certificate under any ordering policy for the recovered
module itself. The selected code works for every host and control
observer. The unfolding depth may depend on their responses. -/
theorem symbolic_all_inputs {limit : Option Nat} {cs : ROBDD.Exact.Certificate}
    (found : proposeWith m sol.analysis.data limit = some cs) :
    ∃ strategy, automatic sol.family args = some strategy ∧
      referenceAutomatic sol args = some strategy ∧
      ∀ {σ : Type} (host : IOEffects.Handler σ) (s : σ) (control : ContLinear.ControlObserver σ),
        let t := report host (execute 0 strategy.code) s control
        t.result ≠ none ∧ (∀ id, ContLinear.Usage id t) ∧
          ∃ k, ∀ d ≥ k,
            report host (sol.family.source args d) s control = t ∧
            report host (execute 0 (sol.family.program args d)) s control = t := by
  have success := complete_of sol found args
  have selected : (automatic sol.family args).isSome = true := by
    unfold automatic
    split
    · rfl
    · rw [Option.isSome_map]
      exact success
  obtain ⟨strategy,hit⟩ := Option.isSome_iff_exists.mp selected
  have same := (automatic_eq_reference sol args).symm.trans hit
  exact ⟨strategy,hit,same,fun host s control => (all_inputs sol args same host s control).2⟩

/-- The initial world includes stdin, files, signal schedules and faults.
The final state includes both output streams and any partial writes. -/
theorem world {strategy : Strategy sol.family args}
    (found : referenceAutomatic sol args = some strategy) (w : HostEffects.World) :
    automatic sol.family args = some strategy ∧
    let t := report HostEffects.handle (execute 0 strategy.code) w
    ∃ k, ∀ d ≥ k,
      let i := report HostEffects.handle (sol.family.source args d) w
      i.result ≠ none ∧ i.result = t.result ∧ i.events = t.events ∧
        i.nextId = t.nextId ∧ i.state = t.state := by
  obtain ⟨selected,done,_,k,fixed⟩ := all_inputs sol args found HostEffects.handle w ContLinear.passive
  refine ⟨selected, ?_⟩
  intro t
  refine ⟨k, fun d le => ?_⟩
  intro i
  have eq : i = t := (fixed d le).1
  rw [eq]
  exact ⟨done,rfl,rfl,rfl,rfl⟩

/-- From the ROBDD verdict alone, select one compiled strategy before
reading the input world. Each world gets its own finite completion
witness. The full report includes resumption tokens, both output
streams, file contents, signal observations and any modeled errors. -/
theorem robdd_world {limit : Option Nat} {cert : ROBDD.Exact.Certificate}
    (found : proposeWith m sol.analysis.data limit = some cert) :
    ∃ strategy, automatic sol.family args = some strategy ∧
      ∀ w : HostEffects.World,
        let t := report HostEffects.handle (execute 0 strategy.code) w
        t.result ≠ none ∧ (∀ id, ContLinear.Usage id t) ∧
          ∃ k, ∀ d ≥ k,
            report HostEffects.handle (sol.family.source args d) w = t ∧
            report HostEffects.handle (execute 0 (sol.family.program args d)) w = t := by
  obtain ⟨strategy,selected,_,complete⟩ := symbolic_all_inputs sol args found
  exact ⟨strategy,selected,fun w => complete HostEffects.handle w ContLinear.passive⟩

/-- One uncapped checker result establishes minimum shared size, the
search and reconstruction bounds and semantic preservation for the same
closure. The depth needed for completion may depend on the input. -/
theorem optimal_world {cert : ROBDD.Exact.Certificate}
    (found : proposeWith m sol.analysis.data none = some cert) :
    ROBDD.Exact.Minimum (graphs m sol.analysis.data) cert ∧
    ∃ strategy, automatic sol.family args = some strategy ∧
      ∀ w : HostEffects.World,
        let t := report HostEffects.handle (execute 0 strategy.code) w
        t.result ≠ none ∧ (∀ id, ContLinear.Usage id t) ∧
          ∃ k, ∀ d ≥ k,
            report HostEffects.handle (sol.family.source args d) w = t ∧
            report HostEffects.handle (execute 0 (sol.family.program args d)) w = t := by
  refine ⟨?_,robdd_world sol args found⟩
  simp only [proposeWith,Option.ite_none_right_eq_some] at found
  exact ROBDD.Exact.minimum found.2

/-- An order reported for this solution certifies both the measured
search bounds and agreement. Termination and agreement need neither
a component-size condition nor successful compression of the prefix table. -/
theorem ordering_world {r} (found : ordering sol = some r) :
    let n := r.val.order.length
    (r.val.largest ≤ n/2 → r.val.work ≤ 2^n) ∧
    (∀ d, r.val.largest ≤ n/2 + d → r.val.work ≤ 4^d * 2^n) ∧
    r.val.subsets ≤ 2^n ∧ r.val.repairs ≤ n * (r.val.before + 1) ∧
    r.val.cutVisits ≤ 2^n ∧
    r.val.extras ≤ 2^n ∧
    r.val.rolling ≤ 2^n ∧ r.val.layerPeak ≤ n * (n * (r.val.before + 1)) ∧
    r.val.attemptSteps ≤ 10 * 2^n ∧
    r.val.attemptSteps + r.val.assignmentBudget ≤ (10+n*(n-1)) * 2^n ∧
    r.val.projectPeak ≤ (n+2) * (3 * (r.val.rootCount + r.val.rootCount * r.val.before)) ∧
    ((r.val.sparse || r.val.recovered) = true → r.val.work = 0) ∧
    r.val.peak ≤ (n+2) * (3 * (r.val.rootCount + r.val.before)) ∧
    ∀ input, ∃ strategy, automatic sol.family input = some strategy ∧
      ∀ w : HostEffects.World,
        let t := report HostEffects.handle (execute 0 strategy.code) w
        t.result ≠ none ∧ (∀ id, ContLinear.Usage id t) ∧
          ∃ k, ∀ d ≥ k,
            report HostEffects.handle (sol.family.source input d) w = t ∧
            report HostEffects.handle (execute 0 (sol.family.program input d)) w = t := by
  obtain ⟨_,peak,_,two,slack,subsets,repairs,cut,extras,rolling,layerPeak,steps,combined,project,fast⟩ := ordering_bound sol found
  refine ⟨two,slack,subsets,repairs,cut,extras,rolling,layerPeak,steps,combined,project,fast,peak,?_⟩
  unfold ordering at found
  split at found
  · rename_i accepted
    exact fun input => robdd_world sol input accepted
  · contradiction

#print axioms ordering_world
#print axioms optimal_world
#print axioms robdd_world
#print axioms automatic_eq_reference
#print axioms all_inputs
#print axioms symbolic_all_inputs
#print axioms world
end Risp.HandlerGroup.SizeChange
