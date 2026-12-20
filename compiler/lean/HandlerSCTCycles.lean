import HandlerSCTClosure

/-!
Only a call with a return path can contribute to a closed walk. Compute
these paths on function names before composing any argument changes.
-/
namespace Risp.HandlerGroup.SizeChange

/-- Reachability in the original call graph, allowing an empty path. -/
inductive Route (base : List Graph) (x : String) : String → Prop where
  | refl : Route base x x
  | step {g : Graph} : Route base x g.src → g ∈ base → Route base x g.dst

variable {base : List Graph} {x y z : String}

theorem Route.trans (a : Route base x y) (b : Route base y z) : Route base x z := by
  induction b with
  | refl => exact a
  | step _ edge ih => exact .step ih edge

private abbrev Adjacency := Std.TreeMap String (List String)

private def index (base : List Graph) : Adjacency :=
  bySource Graph.dst base

/-- Discover all direct successors at once and remove the traversed
edges. Each edge contributes at most one worklist entry, even if
multiple paths lead to the same vertex. -/
private def visit (goal : String) : Nat → Adjacency → List String → Bool
  | 0, _, _ | _, _, [] => false
  | n+1, gs, v :: todo =>
    v == goal || visit goal n (gs.erase v) (gs.getD v [] ++ todo)

/-- Keep exactly the edges whose destination can reach their source. -/
def cyclic (base : List Graph) : List Graph :=
  let m := index base
  base.filter fun g => visit g.src (base.length + 1) m [g.dst]

private def successors (gs : List Graph) (v : String) :=
  (gs.filter (fun g => g.src == v)).map Graph.dst

private def remaining (gs : List Graph) (v : String) :=
  gs.filter (fun g => !(g.src == v))

private def Indexed (m : Adjacency) (gs : List Graph) :=
  ∀ v, m.getD v [] = successors gs v

private theorem indexed (gs : List Graph) : Indexed (index gs) gs :=
  bySource_eq Graph.dst gs

private theorem Indexed.erase {m : Adjacency} (h : Indexed m base) (v : String) :
    Indexed (m.erase v) (remaining base v) := by
  intro u
  simp only [Std.TreeMap.getD_erase, Std.LawfulEqOrd.compare_eq_iff_eq, h u]
  unfold remaining successors
  rw [List.filter_filter]
  split
  · subst v
    simp
  · rename_i ne
    apply congrArg (List.map Graph.dst)
    congr 1
    funext g
    by_cases eq : g.src = v <;> simp [eq,ne]

private theorem Route.lift {v : String} (r : Route (remaining base v) x y) :
    Route base x y := by
  induction r with
  | refl => exact .refl
  | step _ edge prev => exact .step prev (List.mem_filter.mp edge).1

private def Reaches (gs : List Graph) (todo : List String) (goal : String) :=
  ∃ v ∈ todo, Route gs v goal

/-- If a path uses an edge out of v, restart from the destination of
its last such edge. The remaining path then avoids all edges out of v. -/
private theorem expand {todo : List String} {v : String} :
    Reaches base (v :: todo) y ↔
      v = y ∨ Reaches (remaining base v) (successors base v ++ todo) y := by
  constructor
  · rintro ⟨w, hw, route⟩
    induction route with
    | refl =>
      rcases List.mem_cons.mp hw with rfl | rest
      · exact .inl rfl
      · exact .inr ⟨_, List.mem_append_right _ rest, .refl⟩
    | @step g _ edge prev =>
      right
      by_cases src : g.src = v
      · have first : g.dst ∈ successors base v :=
          List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨edge,beq_iff_eq.mpr src⟩,rfl⟩
        exact ⟨_,List.mem_append_left _ first,.refl⟩
      · obtain ⟨q,hq,part⟩ := prev.resolve_left (Ne.symm src)
        exact ⟨q,hq,.step part (List.mem_filter.mpr ⟨edge,by simp [src]⟩)⟩
  · rintro (rfl | ⟨w, hw, route⟩)
    · exact ⟨_,List.mem_cons_self,.refl⟩
    rcases List.mem_append.mp hw with new | old
    · obtain ⟨g,hg,rfl⟩ := List.mem_map.mp new
      obtain ⟨edge,hit⟩ := List.mem_filter.mp hg
      have src : g.src = v := beq_iff_eq.mp hit
      subst v
      exact ⟨_,List.mem_cons_self,(Route.step .refl edge).trans route.lift⟩
    · exact ⟨_,.tail _ old,route.lift⟩

private theorem visit_iff {m : Adjacency} {todo : List String} (n : Nat)
    (idx : Indexed m base) (bound : base.length + todo.length ≤ n) :
    visit y n m todo = true ↔ Reaches base todo y := by
  induction n generalizing base todo m with
  | zero =>
    have empty : todo = [] := List.length_eq_zero_iff.mp (by omega)
    simp [empty, visit, Reaches]
  | succ n ih =>
    cases todo with
    | nil => simp [visit, Reaches]
    | cons v todo =>
      have sizes : (successors base v).length + (remaining base v).length = base.length := by
        unfold successors remaining
        rw [List.length_map, ← List.length_append]
        exact (List.filter_append_perm (fun g => g.src == v) base).length_eq
      have small : (remaining base v).length + (successors base v ++ todo).length ≤ n := by
        rw [List.length_append]
        rw [List.length_cons] at bound
        omega
      rw [visit, idx, Bool.or_eq_true, beq_iff_eq, ih (idx.erase v) small, expand]

theorem cyclic_subset (base : List Graph) : cyclic base ⊆ base :=
  List.filter_sublist.subset

theorem mem_cyclic {g : Graph} : g ∈ cyclic base ↔ g ∈ base ∧ Route base g.dst g.src := by
  simp only [cyclic, List.mem_filter]
  rw [visit_iff _ (indexed base) (by simp)]
  simp [Reaches]

/-- A path survives pruning when its endpoints have a return path.
Splitting the path into two pieces supplies the missing return path
for each piece, using the other piece. -/
private theorem preserved {g : Graph} (mem : g ∈ saturate base) :
    Route base g.src g.dst ∧
      (Route base g.dst g.src → g ∈ saturate (cyclic base)) := by
  refine saturate_induction (base := base)
    (P := fun a => Route base a.src a.dst ∧
      (Route base a.dst a.src → a ∈ saturate (cyclic base))) ?_ ?_ g mem
  · intro a ha
    exact ⟨.step .refl ha, fun back => mem_saturate (mem_cyclic.mpr ⟨ha,back⟩)⟩
  · rintro a b ⟨forwardA,keepA⟩ ⟨forwardB,keepB⟩ ends
    have go : Route base a.dst b.dst := ends.symm ▸ forwardB
    have arrive : Route base a.src b.src := ends ▸ forwardA
    refine ⟨forwardA.trans go, fun back => ?_⟩
    exact saturate_closed _ (keepA (go.trans back)) (keepB (back.trans arrive)) ends

theorem closed_walk {base : List Graph} {g : Graph} (mem : g ∈ saturate base)
    (loop : g.src = g.dst) : g ∈ saturate (cyclic base) :=
  (preserved mem).2 (by rw [loop]; exact .refl)

#print axioms cyclic_subset
#print axioms mem_cyclic
#print axioms closed_walk
end Risp.HandlerGroup.SizeChange
