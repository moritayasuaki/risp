import Editor

namespace Risp.Editor

structure Snapshot where
  revision : Nat
  nextId : Nat
  tree : Draft

inductive Change where
  | give | refine
  deriving DecidableEq, Repr

def counterMax : Nat := 2^53 - 1

def Snapshot.Valid (s : Snapshot) : Prop :=
  s.revision ≤ counterMax ∧ s.nextId ≤ counterMax ∧
  ((goals s.tree).map Goal.id).Nodup ∧ ∀ g ∈ goals s.tree, g.id < s.nextId

instance (s : Snapshot) : Decidable s.Valid := by
  unfold Snapshot.Valid
  infer_instance

private def childPolicy (kind : Change) (children : List Goal) : Bool :=
  match kind with
  | .give => children.isEmpty
  | .refine => !children.isEmpty

/-- The editor replaces the selected source hole before expanding external rules.
The counter belongs to the snapshot and survives removal of the largest ID. -/
def change? (s : Snapshot) (kind : Change) (h : Goal) (fragment : Draft) : Option Snapshot := do
  guard (decide s.Valid && decide (h ∈ goals s.tree) && s.revision < counterMax)
  let children := goals fragment
  guard (childPolicy kind children && children.all (fun g => s.nextId ≤ g.id))
  let next := children.foldl (fun n g => max n (g.id+1)) s.nextId
  let out := Snapshot.mk (s.revision+1) next (fill h fragment s.tree)
  guard (decide out.Valid)
  return out

private theorem next_mono (children : List Goal) (n : Nat) :
    n ≤ children.foldl (fun k g => max k (g.id+1)) n := by
  induction children generalizing n with
  | nil => exact Nat.le_refl _
  | cons g gs ih => exact Nat.le_trans (Nat.le_max_left ..) (ih _)

/-- A free-form source edit may move or remove old holes and allocate new IDs.
    The complete proposed tree is validated before its revision is exposed. -/
def revise? (s : Snapshot) (tree : Draft) : Option Snapshot := do
  guard (decide s.Valid && s.revision < counterMax)
  let holes := goals tree
  guard (holes.all (fun g => decide (s.nextId ≤ g.id ∨ g ∈ goals s.tree)))
  let next := holes.foldl (fun n g => max n (g.id+1)) s.nextId
  let t := Snapshot.mk (s.revision+1) next tree
  guard (decide t.Valid)
  return t

theorem revised_snapshot (ok : revise? s tree = some t) :
    t.Valid ∧ t.tree = tree ∧ t.revision = s.revision+1 ∧ s.nextId ≤ t.nextId ∧
      ∀ g ∈ goals t.tree, g.id < s.nextId → g ∈ goals s.tree := by
  unfold revise? at ok
  simp only [guard, Bind.bind, Option.bind, pure, Pure.pure] at ok
  split at ok <;> try contradiction
  split at ok <;> try contradiction
  rename_i eligible
  split at ok <;> try contradiction
  rename_i valid
  split at valid <;> try contradiction
  rename_i validTree
  split at eligible <;> try contradiction
  rename_i permitted
  cases ok
  refine ⟨of_decide_eq_true validTree, rfl, rfl, next_mono .., ?_⟩
  intro g mem below
  have candidates := List.all_eq_true.mp permitted g mem
  exact (of_decide_eq_true candidates).resolve_left (by omega)

#print axioms revised_snapshot

private theorem change_facts (ok : change? s k h f = some t) :
    s.Valid ∧ h ∈ goals s.tree ∧
    (childPolicy k (goals f) = true ∧ ∀ g ∈ goals f, s.nextId ≤ g.id) ∧
    t.Valid ∧ t.revision = s.revision+1 ∧ s.nextId ≤ t.nextId ∧ t.tree = fill h f s.tree := by
  unfold change? at ok
  simp only [guard, Bind.bind, Option.bind, pure, Pure.pure] at ok
  split at ok <;> try contradiction
  rename_i start
  split at ok <;> try contradiction
  rename_i insertOk
  split at ok <;> try contradiction
  rename_i endOk
  simp_all [Bool.and_eq_true,List.all_eq_true]
  subst t
  exact ⟨rfl,next_mono ..,rfl⟩

theorem change_valid (ok : change? s k h f = some t) :
    t.Valid ∧ t.revision = s.revision+1 ∧ s.nextId ≤ t.nextId := by
  obtain ⟨_,_,_,valid,rev,ids,_⟩ := change_facts ok
  exact ⟨valid,rev,ids⟩

theorem fresh_children (ok : change? s k h f = some t) (child : Goal)
    (mem : child ∈ goals f) : s.nextId ≤ child.id ∧ child.id ≠ h.id := by
  obtain ⟨valid,active,⟨_,fresh⟩,_⟩ := change_facts ok
  have old := valid.2.2.2 h active
  have new := fresh child mem
  exact ⟨new, by omega⟩

theorem change_elaborates (ok : change? s k h f = some t) (choice : Goal → Raw) :
    elaborate choice t.tree = elaborate (composed choice h f) s.tree := by
  obtain ⟨_,_,_,_,_,_,rflTree⟩ := change_facts ok
  rw [rflTree, refine_composes]

theorem change_preserves_preparation {α : Type} (prepare : Raw → α)
    (ok : change? s k h f = some t) (choice : Goal → Raw) :
    prepare (elaborate choice t.tree) = prepare (elaborate (composed choice h f) s.tree) :=
  congrArg prepare (change_elaborates ok choice)

theorem goals_fill (tree fragment : Draft) (h : Goal) :
    goals (fill h fragment tree) =
      (goals tree).flatMap (fun g => if g = h then goals fragment else [g]) := by
  induction tree with
  | hole g => by_cases eq : g = h <;> simp [fill,goals,eq]
  | _ => simp_all [fill,goals,List.flatMap_append]

theorem active_after (ok : change? s k h f = some t) (g : Goal) :
    g ∈ goals t.tree ↔ g ∈ goals f ∨ (g ≠ h ∧ g ∈ goals s.tree) := by
  obtain ⟨_,active,_,_,_,_,out⟩ := change_facts ok
  rw [out,goals_fill,List.mem_flatMap]
  constructor
  · rintro ⟨item,mem,answer⟩
    by_cases eq : item = h
    · exact Or.inl (by simpa [eq] using answer)
    · simp [eq] at answer
      exact Or.inr (answer ▸ ⟨eq,mem⟩)
  · rintro (child | ⟨other,old⟩)
    · exact ⟨h,active,by simpa using child⟩
    · exact ⟨g,old,by simp [other]⟩

theorem selected_retires (ok : change? s k h f = some t) :
    h ∉ goals t.tree := by
  intro mem
  rcases (active_after ok h).mp mem with child | ⟨other,_⟩
  · exact (fresh_children ok h child).2 rfl
  · exact other rfl

theorem give_closed (ok : change? s .give h f = some t) : goals f = [] := by
  have policy := (change_facts ok).2.2.1.1
  simpa [childPolicy] using policy

theorem refine_open (ok : change? s .refine h f = some t) : goals f ≠ [] := by
  have policy := (change_facts ok).2.2.1.1
  simpa [childPolicy] using policy

#print axioms change_valid
#print axioms fresh_children
#print axioms change_preserves_preparation
#print axioms active_after
#print axioms selected_retires
#print axioms give_closed
#print axioms refine_open

end Risp.Editor
