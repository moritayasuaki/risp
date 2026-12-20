import HandlerWFCore
import HandlerValidation

/-! Instantiate well-founded executions with validated handler groups.
The example exhibits convergence without a uniform unfolding depth. -/
namespace Risp.HandlerWF
open IOCompiler (Val)
open IOEffects (Handler)
open EffectHandlers (Row Closed Permitted)
open DeepHandlers (Flow execute report)
open HandlerComposition (Group direct)
open HandlerRecursion (Total)
open ContLinear (ControlObserver Usage)

/-- Agreement also applies to solution tables with linked closures. The
checked entry supplies a closed effect row. The extra premise concerns
descent on the lexical call instances, including their saved arguments. -/
theorem solution_all_inputs {m : HandlerGroup.Module} (sol : HandlerGroup.Solution m)
    {rel : HandlerGroup.Instance → HandlerGroup.Instance → Prop}
    (wf : WellFounded rel) (ok : Descending sol.lexical rel) (closed : Closed sol.row)
    (args : List Val) (host : Handler σ) (s : σ) (control : ControlObserver σ) :
    let i := (sol.graph.startKey, args)
    let r := report host (source wf sol.lexical ok i 0) s control
    let t := report host
      (execute 0 (compile wf sol.linked (by rw [sol.linked_eq]; exact ok) i)) s control
    r.result ≠ none ∧ t.result ≠ none ∧ r = t ∧
      (∀ id, Usage id t) ∧ (∀ e ∈ t.events, Permitted sol.row e) := by
  have same (x : Group (HandlerGroup.signatures sol.rows)) (h : x = sol.lexical)
      (desc : Descending x rel) : compile wf x desc = compile wf sol.lexical ok := by
    subst x
    rfl
  simp only [same sol.linked sol.linked_eq]
  exact all_inputs wf sol.lexical ok (sol.graph.startKey,args) closed host s control

open HandlerValidation (check lookup effects hosts)

/-- Apply the byte validator to the original source and the candidate
Rust artifact. The validator recovers the entry and its lexical and
linked groups. A proof of descent on that group then suffices for all
inputs without a fuel parameter or an assumption that either run ends. -/
theorem checked_well_founded {kind src rust m name e forms}
    (ok : check kind src rust = .ok m) (selected : lookup m name 0 = .ok e)
    (parsed : HandlerExtension.readForms src = .ok forms)
    (group : HandlerGroup.prepare forms = .ok m) :
    ∃ (mod : HandlerGroup.Module) (sol : HandlerGroup.Solution mod)
      (closed : Closed sol.row),
      (do HandlerGroup.read (← HandlerExtension.readForms src)) = .ok mod ∧
      (∃ text, HandlerGroup.render kind mod = .ok text ∧ text.toUTF8 = rust) ∧
      e = sol.asEntry closed ∧ sol.graph.root.name = name ∧
      effects src name 0 = .ok (hosts e) ∧
      ∀ (rel : HandlerGroup.Instance → HandlerGroup.Instance → Prop)
        (wf : WellFounded rel) (desc : Descending sol.lexical rel)
        (args : List Val) (host : Handler σ) (s : σ) (control : ControlObserver σ),
        let i := (sol.graph.startKey, args)
        let r := report host (source wf sol.lexical desc i 0) s control
        let t := report host
          (execute 0 (compile wf sol.linked (by rw [sol.linked_eq]; exact desc) i)) s control
        r.result ≠ none ∧ t.result ≠ none ∧ r = t ∧
          (∀ id, Usage id t) ∧ (∀ ev ∈ t.events, Permitted sol.row ev) ∧
          ∃ k, ∀ d ≥ k,
            report host (sol.family.source args d) s control = r ∧
            report host (execute 0 (sol.family.program args d)) s control = t := by
  obtain ⟨mod,sol,closed,read,bytes,entry,named,eff,_⟩ :=
    HandlerValidation.checked_higher_order (σ := σ) ok selected parsed group
  refine ⟨mod,sol,closed,read,bytes,entry,named,eff,?_⟩
  intro rel wf desc args host s control i r t
  obtain ⟨done,done',same,linear,row⟩ := solution_all_inputs sol wf desc closed args host s control
  obtain ⟨k,eq⟩ := convergence wf sol.lexical desc i host s control
  refine ⟨done,done',same,linear,row,k,fun d le => ⟨(eq d le).1,?_⟩⟩
  rw [sol.family.correct]
  exact Eq.trans (eq d le).1 same

namespace Example

/-- Read one line, then perform one handled operation per character.
Every operation prints before resuming and logs after the recursive tail
has returned. The input line can be longer than any proposed depth. -/
inductive Key where
  | main
  | loop (n : Nat)

def earlier : Key → Key → Prop
  | .loop _, .main => True
  | .loop m, .loop n => m < n
  | _, _ => False

theorem wf : WellFounded earlier := by
  have loop (n : Nat) : Acc earlier (.loop n) := by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      refine .intro _ ?_
      intro j h
      cases j with
      | main => contradiction
      | loop m => exact ih m h
  constructor
  intro i
  cases i with
  | loop n => exact loop n
  | main =>
    refine .intro _ ?_
    intro j h
    cases j with
    | main => contradiction
    | loop n => exact loop n

def effects : Key → Row
  | .main => [.host .readLine, .host .print, .host .eprint]
  | .loop _ => [.operation "Tick.step"]

def count : Val → Nat
  | .str s => s.length
  | _ => 0

def group : Group effects
  | .main =>
    .letIn (.ask .readLine .str) fun text =>
      .scope (· == "Tick.step") (.call (rows := effects) (Key.loop (count text)))
        (pre := fun _ => [.host .print]) (post := fun _ => [.host .eprint])
        (fun _ _ => .ask (.print "tick") (fun _ => .unit))
        (fun _ _ _ => (2,.unit))
        (fun _ _ _ v => .ask (.eprint "back") (fun _ => v))
  | .loop 0 => .widen (.ret .unit) (List.nil_subset _)
  | .loop (n+1) =>
    .widen (.letIn (.perform 1 "Tick.step" []) (fun _ => .call (rows := effects) (Key.loop n)))
      (by simp [effects])

theorem decreases : Descending group earlier := by
  intro k
  cases k with
  | main => simp [group,Below,earlier]
  | loop n => cases n <;> simp [group,Below,earlier]

theorem checked (host : Handler σ) (s : σ) (control : ControlObserver σ) :
    let r := report host (source wf group decreases .main 0) s control
    let t := report host (execute 0 (compile wf group decreases .main)) s control
    r.result ≠ none ∧ t.result ≠ none ∧ r = t ∧
      (∀ id, Usage id t) ∧ (∀ e ∈ t.events, Permitted (effects .main) e) :=
  all_inputs wf group decreases .main (by simp [Closed,effects]) host s control

/-- A natural-valued rank on these keys would have to put the main
invocation strictly above every finite countdown. -/
theorem no_nat_rank (rank : Key → Nat) : ¬HandlerComposition.Ranked group rank := by
  intro ranked
  have lower (n : Nat) : n < rank (.loop n) := by
    induction n with
    | zero => exact (ranked _).1
    | succ n ih =>
      have call := (ranked (.loop (n+1))).2
      simp only [group,HandlerComposition.Smaller] at call
      have smaller : rank (.loop n) < rank (.loop (n+1)) := call.2 .unit
      omega
  let text := String.ofList (List.replicate (rank .main) 'x')
  have main := (ranked .main).2
  simp only [group,HandlerComposition.Smaller] at main
  have edge := (main.2 (.str text)).1
  simp only [count,text,String.length_ofList,List.length_replicate] at edge
  exact Nat.lt_asymm edge (lower _)

private def pending : Nat → Flow 0 0
  | 0 => .cutoff
  | n+1 => .request 1 "Tick.step" [] (fun _ => pending n)

private theorem pending_bind (d : Nat) (k : DeepHandlers.Answer → Flow 0 0) :
    DeepHandlers.bind (pending d) k = pending d := by
  induction d <;> simp_all [pending,DeepHandlers.bind]

private theorem preview_loop (d : Nat) :
    HandlerComposition.unfoldGroup group d (.loop d) 0 = pending d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [HandlerComposition.unfoldGroup]
    simp only [group,direct,DeepHandlers.bind,ih,pending_bind,pending]

private theorem preview_cutoff (d : Nat)
    (finish : String → List Val → Val → Val → Flow 0 0)
    (ret : DeepHandlers.Answer → Flow 0 0) :
    ¬Total (DeepHandlers.bind (HandlerComposition.lexical (· == "Tick.step")
      (fun _ _ _ => .ask (.print "tick") (fun _ => .done ⟨.unit,.unit⟩) none)
      (fun _ _ _ => (2,.unit)) finish (pending d)) ret) := by
  induction d generalizing ret with
  | zero => exact fun h => h
  | succ d ih =>
    simp only [pending,HandlerComposition.lexical,beq_self_eq_true,↓reduceIte,DeepHandlers.bind,Total,
      DeepHandlers.bind_bind]
    exact fun h => ih _ (h ())

/-- Even when the entry is fixed, no finite unfolding suffices for
every reply. A line of d characters forces d + 1 countdown calls. -/
theorem no_uniform_depth (d : Nat) :
    ¬Total (HandlerComposition.unfoldGroup group d .main 0) := by
  cases d with
  | zero => exact fun h => h
  | succ n =>
    intro all
    rw [HandlerComposition.unfoldGroup] at all
    simp only [group,direct,DeepHandlers.bind,Total] at all
    have bad := all (String.ofList (List.replicate n 'x'))
    simp only [count,String.length_ofList,List.length_replicate,preview_loop,pending_bind] at bad
    exact preview_cutoff n _ _ bad

end Example
#print axioms solution_all_inputs
#print axioms checked_well_founded
#print axioms Example.checked
#print axioms Example.no_nat_rank
#print axioms Example.no_uniform_depth
end Risp.HandlerWF
