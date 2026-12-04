import CallMachine
import Loans
import Cleanup

namespace Risp.StoreSafety

open Risp.Core (Ty Globals)
open Risp.CallMachine (Value Typed)
open Risp.Flow (Place Within Overlap)

def child (p : Place) (right : Bool) : Place := {p with fields := p.fields ++ [right]}

def leaves (p : Place) : Ty → List (Place × Ty)
  | .pair a b => leaves (child p false) a ++ leaves (child p true) b
  | t => [(p,t)]

/-- Read the actual leaves, requiring both halves of a pair. A hole in either
half causes failure even when that field is many projections below the root. -/
def gather (store : Place → Option Value) (p : Place) : Ty → Option Value
  | .pair a b => do
    let left ← gather store (child p false) a
    let right ← gather store (child p true) b
    return .pair left right
  | _ => store p

def Available (g : Globals) (s : Place → Option Value) (p : Place) (t : Ty) : Prop :=
  ∀ q u, (q,u) ∈ leaves p t → ∃ v, s q = some v ∧ Typed g v u

theorem typed_gather (g : Globals) (s : Place → Option Value) (p : Place) (t : Ty)
    (available : Available g s p t) : ∃ v, gather s p t = some v ∧ Typed g v t := by
  cases t with
  | pair a b =>
    obtain ⟨l,hl,tl⟩ := typed_gather g s (child p false) a (by
      intro q u mem; exact available _ _ (List.mem_append_left _ mem))
    obtain ⟨r,hr,tr⟩ := typed_gather g s (child p true) b (by
      intro q u mem; exact available _ _ (List.mem_append_right _ mem))
    exact ⟨.pair l r, by simp [gather,hl,hr],.pair tl tr⟩
  | _ => exact available p _ (by simp [leaves])
termination_by sizeOf t

/-- After a successful graph check, typed ground leaves selected for a value
can be gathered in the reached concrete store. 'readAt' maps selected leaves
to graph indices and supplies their ground type assignment. -/
theorem checked_read {program : Risp.Flow.Resolved n l Value} (good : program.check = some known)
    (start : Risp.Flow.Present (fun i => program.initialized i = true) initial)
    (reach : Risp.Flow.Reach (program.graph known) program.entry initial pc s)
    (shape : ∀ q u, (q,u) ∈ leaves p t → ∃ i, known pc i = true ∧
      (∀ v, s i = some v → backing q = some v ∧ Typed globals v u)) :
    ∃ v, gather backing p t = some v ∧ Typed globals v t := by
  have live := (Risp.Flow.checked_graph_safe good start reach).1
  apply typed_gather
  intro q u inside
  obtain ⟨i,on,atLeaf⟩ := shape q u inside
  obtain ⟨v,found⟩ := live i on
  exact ⟨v,atLeaf v found⟩

/-- Typed store updates install a value of the existing declared type and leave
all other backing addresses unchanged. -/
def install (heap : Risp.CallMachine.Heap) (p : Place) (v : Value) : Risp.CallMachine.Heap :=
  fun q => if q = p then some v else heap q

theorem install_typed {m : Risp.CallMachine.Module} (valid : Risp.CallMachine.HeapTyping m heap)
    (declared : m.layout p = some ty) (typed : Typed m.globals v ty) :
    Risp.CallMachine.HeapTyping m (install heap p v) := by
  intro a t h
  by_cases same : a = p
  · subst a
    obtain rfl := Option.some.inj (declared.symm.trans h)
    exact ⟨v,by simp [install],typed⟩
  · obtain ⟨w,hw,wt⟩ := valid a t h
    exact ⟨w,by simp [install,same,hw],wt⟩

private theorem within_self (p : Place) : Within p p := ⟨rfl,List.prefix_refl _⟩

/-- If a caller authority is pinned at dispatch, an exclusive access earlier
on the same path cannot alter that target. This applies also to narrower
dynamic projections of either static footprint. -/
theorem pinned_update_unchanged {cfg : Risp.Flow.Loans N}
    (path : Risp.Flow.NoIssue cfg g pc dispatch) (pin : cfg.uses dispatch g)
    (allow : cfg.live pc g → ¬Overlap updateFoot loanFoot)
    (writer : Within destination updateFoot) (target : Within backing loanFoot) :
    install heap destination value backing = heap backing := by
  have live := Risp.Flow.dispatch_pin_live path pin
  have disjoint := allow live
  have ne : backing ≠ destination := by
    intro same
    subst backing
    exact disjoint (Risp.Flow.footprint_overlap writer target (.inl (within_self _)))
  simp [install,ne]

/-- Call continuations retain all pending operand typing and every valid pin
when the backing heap changes on disjoint addresses. -/
theorem transport_frames {m : Risp.CallMachine.Module}
    (typed : Risp.CallMachine.ReturnsTo m heap finalTy frames result)
    (unchanged : ∀ f ∈ frames, ∀ a ∈ f.pinned, nextHeap a = heap a) :
    Risp.CallMachine.ReturnsTo m nextHeap finalTy frames result := by
  induction typed with
  | halt => exact .halt
  | resume values continuation pins _ induction =>
    apply Risp.CallMachine.ReturnsTo.resume values continuation
    · intro a mem
      rw [unchanged _ (List.mem_cons_self) a mem]
      exact pins a mem
    · exact induction fun f member => unchanged f (List.mem_cons_of_mem _ member)

/-- Each administrative control step or checked heap exchange maintains a typed
driver. HeapStep is a concrete replacement at a layout-backed place; all caller
pins must be disjoint. Its preservation proof uses the installed value at once. -/
structure Driver where
  heap : Risp.CallMachine.Heap
  control : Risp.CallMachine.Config

inductive Transition (m : Risp.CallMachine.Module) : Driver → Driver → Prop where
  | control (ok : Risp.CallMachine.drive m s.heap s.control = some next) :
      Transition m s ⟨s.heap,next⟩
  | exchange (sr : s.control = .active code vals frames)
      (decl : m.layout p = some t) (rhs : Typed m.globals v t)
      (noPin : ∀ f ∈ frames, ∀ a ∈ f.pinned, ¬Overlap p a) :
      Transition m s ⟨install s.heap p v,s.control⟩

inductive Reached (m : Risp.CallMachine.Module) (start : Driver) : Driver → Prop where
  | init : Reached m start start
  | next : Reached m start s → Transition m s t → Reached m start t

def DriverOK (m : Risp.CallMachine.Module) (finalTy : Ty) (s : Driver) : Prop :=
  Risp.CallMachine.HeapTyping m s.heap ∧ Risp.CallMachine.Good m s.heap finalTy s.control

theorem driver_preserves (bodies : Risp.CallMachine.BodyTyping m)
    (inv : DriverOK m t s) (transition : Transition m s next) : DriverOK m t next := by
  rcases s with ⟨heap,control⟩
  rcases inv with ⟨heapOK,execOK⟩
  cases transition with
  | control step =>
    refine ⟨heapOK,?_⟩
    cases execOK with
    | final => simp [Risp.CallMachine.drive] at step
    | active typed vals k =>
      obtain ⟨_,st,after⟩ := Risp.CallMachine.call_step_safe bodies heapOK typed vals k
      cases st.symm.trans step
      exact after
  | exchange active declared rhs noPin =>
    dsimp at active
    subst control
    refine ⟨install_typed heapOK declared rhs,?_⟩
    cases execOK with
    | active types values k =>
      apply Risp.CallMachine.Good.active types values
      apply transport_frames k
      intro f member a pinned
      have ne : a ≠ _ := fun eq => noPin f member a pinned (.inl (eq ▸ within_self _))
      simp [install,ne]

theorem driver_prefix_safety (bodies : Risp.CallMachine.BodyTyping m)
    (initial : DriverOK m ty entry) (path : Reached m entry s) :
    DriverOK m ty s ∧ ((∃ v, s.control = .final v ∧ Typed m.globals v ty) ∨ ∃ next, Transition m s next) := by
  have invariant : DriverOK m ty s := by
    induction path with
    | init => exact initial
    | next _ step prior => exact driver_preserves bodies prior step
  refine ⟨invariant,?_⟩
  have split := (Risp.CallMachine.control_prefix_safety bodies invariant.1 invariant.2 .start).2
  rcases split with final | ⟨d,step⟩
  · exact .inl final
  · exact .inr ⟨_,.control step⟩

#print axioms checked_read
#print axioms pinned_update_unchanged
#print axioms driver_prefix_safety

end Risp.StoreSafety
