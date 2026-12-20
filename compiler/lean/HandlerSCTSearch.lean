import HandlerSCTAntichain

/-!
Reachability for a symbolic graph store. Each generator is introduced
and prepended to the current paths. Later generators in the same sweep
can already use the new paths. Engine laws describe the store through
membership, independent of node sharing and cache layout.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD

structure Engine (α : Type) where
  ok : α → Prop
  mem : α → Graph → Prop
  empty : α
  extend : Graph → α → α
  same : α → α → Bool
  safe : α → Bool
  init : ok empty
  absent : ∀ g, ¬ mem empty g
  step : ∀ a s, ok s → ok (extend a s)
  step_iff : ∀ a s, ok s → ∀ g, mem (extend a s) g ↔
    mem s g ∨ g = a ∨ ∃ b, mem s b ∧ a.dst = b.src ∧ compose a b = g
  same_iff : ∀ s t, ok s → ok t → (same s t = true ↔ ∀ g, mem s g ↔ mem t g)
  safe_iff : ∀ s, ok s → (safe s = true ↔ ∀ g, mem s g → passes g = true)

namespace Engine
variable {α : Type} (e : Engine α) {base : List Graph} {s t : α}

private def sweep (s : α) : List Graph → α
  | [] => s
  | a :: rest => sweep (e.extend a s) rest

private def walk (base : List Graph) : Nat → α → Option α
  | 0, _ => none
  | n+1, s =>
    if e.safe s then
      let t := e.sweep s base
      if e.same s t then some s else walk base n t
    else none

def solve (base : List Graph) : Option α := e.walk base (volume base + 1) e.empty

private def Valid (base : List Graph) (s : α) : Prop :=
  e.ok s ∧ ∀ g, e.mem s g → g ∈ saturate base

private theorem sweep_spec (edges : List Graph) (sub : edges ⊆ base) (valid : e.Valid base s) :
    e.Valid base (e.sweep s edges) ∧
    (∀ g, e.mem s g → e.mem (e.sweep s edges) g) ∧
    ∀ a ∈ edges, e.mem (e.sweep s edges) a ∧
      ∀ b, e.mem s b → a.dst = b.src → e.mem (e.sweep s edges) (compose a b) := by
  induction edges generalizing s with
  | nil => exact ⟨valid,fun _ h => h,by simp⟩
  | cons a rest ih =>
    have edge := mem_saturate (sub List.mem_cons_self)
    have ext := e.step_iff a s valid.1
    have keep (g) (hg : e.mem s g) := (ext g).mpr (.inl hg)
    have next : e.Valid base (e.extend a s) := by
      refine ⟨e.step a s valid.1,?_⟩
      intro g hg
      rcases (ext g).mp hg with h | rfl | ⟨b,hb,ends,rfl⟩
      · exact valid.2 g h
      · exact edge
      · exact saturate_closed base edge (valid.2 b hb) ends
    obtain ⟨done,prior,later⟩ := ih (fun _ h => sub (.tail _ h)) next
    refine ⟨done,fun g hg => prior g (keep g hg),?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | h
    · refine ⟨prior _ ((ext _).mpr (.inr (.inl rfl))),?_⟩
      intro b hb ends
      exact prior _ ((ext _).mpr (.inr (.inr ⟨b,hb,ends,rfl⟩)))
    · exact ⟨(later c h).1,fun b hb => (later c h).2 b (keep b hb)⟩

/-- At a fixed point, all generators are present and each can prefix
any path. Associativity extends this property to arbitrary paths. -/
private theorem complete (valid : e.Valid base s) (stop : e.same s (e.sweep s base) = true) :
    ∀ g, e.mem s g ↔ g ∈ saturate base := by
  obtain ⟨next,_,step⟩ := e.sweep_spec base (fun _ h => h) valid
  have fixed := (e.same_iff _ _ valid.1 next.1).mp stop
  have full := saturate_induction (base := base)
    (P := fun a => e.mem s a ∧ ∀ b, e.mem s b → a.dst = b.src → e.mem s (compose a b))
    (by
      intro a ha
      exact ⟨(fixed a).mpr (step a ha).1,fun b hb ends =>
        (fixed _).mpr ((step a ha).2 b hb ends)⟩)
    (by
      rintro a b ⟨_,pa⟩ ⟨hb,pb⟩ ends
      refine ⟨pa _ hb ends,fun c hc bc => ?_⟩
      rw [compose_assoc]
      exact pa _ (pb _ hc bc) ends)
  exact fun g => ⟨valid.2 g,fun hg => (full g hg).1⟩

open Classical in
/-- Proof-only count of absent paths. The executable uses only the
arithmetic upper bound, so it never builds the concrete universe. -/
private noncomputable def unseen (base : List Graph) (s : α) :=
  (universeOf base).filter (fun g => decide (¬ e.mem s g))

private theorem progress (valid : e.Valid base s) (next : e.Valid base t)
    (prior : ∀ g, e.mem s g → e.mem t g) (more : e.same s t ≠ true) :
    (e.unseen base t).length < (e.unseen base s).length := by
  classical
  have split : e.unseen base t =
      (e.unseen base s).filter (fun g => decide (¬ e.mem t g)) := by
    unfold unseen
    rw [List.filter_filter]
    congr 1
    funext g
    by_cases h : e.mem s g
    · simp [h,prior g h]
    · simp [h]
  have fresh : ∃ g, e.mem t g ∧ ¬ e.mem s g := by
    apply Classical.byContradiction
    intro none
    exact more ((e.same_iff _ _ valid.1 next.1).mpr fun g =>
      ⟨prior g,fun hg => Classical.byContradiction fun no => none ⟨g,hg,no⟩⟩)
  obtain ⟨g,hg,absent⟩ := fresh
  have mem := saturate_induction (base := base) (P := fun a => a ∈ universeOf base)
    (fun _ ha => base_subset base ha) (fun _ _ ha hb _ => compose_mem ha hb) g (next.2 g hg)
  rw [split]
  exact List.length_filter_lt_length_iff_exists.mpr
    ⟨g,List.mem_filter.mpr ⟨mem,decide_eq_true absent⟩,fun miss => of_decide_eq_true miss hg⟩

private def Correct (base : List Graph) (out : Option α) : Prop :=
  out.isSome = (saturate base).all passes ∧
  ∀ s, out = some s → e.ok s ∧ ∀ g, e.mem s g ↔ g ∈ saturate base

private theorem walk_correct (n : Nat) (valid : e.Valid base s)
    (bound : (e.unseen base s).length < n) :
    e.Correct base (e.walk base n s) := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [walk]
    split
    · rename_i pass
      dsimp only
      split
      · rename_i stop
        have eq := e.complete valid stop
        have ok := (e.safe_iff _ valid.1).mp pass
        refine ⟨Eq.symm (List.all_eq_true.mpr fun g hg => ok g ((eq g).mpr hg)),?_⟩
        intro t found
        cases found
        exact ⟨valid.1,eq⟩
      · rename_i busy
        obtain ⟨next,prior,_⟩ := e.sweep_spec base (fun _ h => h) valid
        exact ih next (Nat.lt_of_lt_of_le (e.progress valid next prior busy)
          (Nat.le_of_lt_succ bound))
    · rename_i failed
      refine ⟨Eq.symm (Bool.eq_false_iff.mpr ?_),by simp⟩
      intro pass
      exact failed ((e.safe_iff _ valid.1).mpr fun g hg =>
        List.all_eq_true.mp pass g (valid.2 g hg))

private theorem correct (base : List Graph) : e.Correct base (e.solve base) := by
  refine e.walk_correct _ ⟨e.init,fun g hg => False.elim (e.absent g hg)⟩ ?_
  rw [← volume_eq]
  exact Nat.lt_succ_of_le List.filter_sublist.length_le

/-- Every productive sweep finds a new concrete path, so the finite
search budget preserves both acceptance and rejection. -/
theorem solve_eq (base : List Graph) : (e.solve base).isSome = (saturate base).all passes :=
  (e.correct base).1

/-- A successful result denotes precisely the least nonempty-path
closure, including paths between distinct endpoints. -/
theorem result (ok : e.solve base = some s) : e.ok s ∧ ∀ g, e.mem s g ↔ g ∈ saturate base :=
  (e.correct base).2 s ok

#print axioms solve_eq
#print axioms result

end Engine
end Risp.HandlerGroup.SizeChange.ROBDD
