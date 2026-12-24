import HandlerSCTGraph

/-!
Compute the closure of a collection of size-change graphs under nonempty
composition. The executable code counts a finite universe arithmetically.
Only the proof constructs the list of all possible graphs. Every productive
round removes at least one member of this list from the missing set.
-/
namespace Risp.HandlerGroup.SizeChange

/-- A composed slot either loses its source or keeps a source index
from the first graph, with strictness possibly strengthened. -/
private def variants : Arc → List Arc
  | none => []
  | some (i,_) => [some (i,false), some (i,true)]

private def alphabet (base : List Graph) : List Arc :=
  none :: (base.flatMap Graph.arcs).flatMap variants

private def words (letters : List Arc) : Nat → List (List Arc)
  | 0 => [[]]
  | n+1 => letters.flatMap fun a => (words letters n).map (a :: ·)

def universeOf (base : List Graph) : List Graph :=
  base.flatMap fun b => base.flatMap fun a =>
    (words (alphabet base) b.arcs.length).map (fun xs => ⟨a.src,b.dst,xs⟩)

/-- Count all possible endpoint pairs and output slot lists, allowing
duplicates. This number is a termination measure for the analysis. -/
def volume (base : List Graph) : Nat :=
  let k := (alphabet base).length
  (base.map fun b => base.length * k ^ b.arcs.length).sum

private theorem const_sum (xs : List α) (k : Nat) :
    (xs.map (fun _ => k)).sum = xs.length * k := by
  change (xs.map (Function.const α k)).sum = _
  rw [List.map_const, List.sum_replicate_nat]

private theorem words_length (letters : List Arc) (n : Nat) :
    (words letters n).length = letters.length ^ n := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    simp only [words, List.length_flatMap, List.length_map, ih, const_sum]
    rw [Nat.pow_succ, Nat.mul_comm]

theorem volume_eq (base : List Graph) : (universeOf base).length = volume base := by
  simp only [universeOf, List.length_flatMap, List.length_map, words_length, const_sum, volume]

private theorem mem_words {letters xs : List Arc} {n : Nat} :
    xs ∈ words letters n ↔ xs.length = n ∧ ∀ a ∈ xs, a ∈ letters := by
  induction n generalizing xs with
  | zero => cases xs <;> simp [words]
  | succ n ih =>
    cases xs with
    | nil =>
      constructor
      · intro h
        rw [words] at h
        obtain ⟨_,_,rest⟩ := List.mem_flatMap.mp h
        obtain ⟨_,_,eq⟩ := List.mem_map.mp rest
        contradiction
      · rintro ⟨len,_⟩
        contradiction
    | cons x xs =>
      simp [words, ih]
      exact and_left_comm

private theorem mem_universe {base : List Graph} {g : Graph} :
    g ∈ universeOf base ↔ (∃ a ∈ base, g.src = a.src) ∧
      (∃ b ∈ base, g.dst = b.dst ∧ g.arcs.length = b.arcs.length) ∧
      ∀ a ∈ g.arcs, a ∈ alphabet base := by
  simp only [universeOf, List.mem_flatMap, List.mem_map, mem_words]
  constructor
  · rintro ⟨b,hb,a,ha,xs,⟨len,hxs⟩,rfl⟩
    exact ⟨⟨a,ha,rfl⟩,⟨b,hb,rfl,len⟩,hxs⟩
  · rintro ⟨⟨a,ha,src⟩, ⟨b,hb,dst,len⟩, hxs⟩
    exact ⟨b,hb,a,ha,g.arcs,⟨len,hxs⟩,by rw [← src, ← dst]⟩

theorem base_subset (base : List Graph) : base ⊆ universeOf base := by
  intro g hg
  refine mem_universe.mpr ⟨⟨g,hg,rfl⟩,⟨g,hg,rfl,rfl⟩,?_⟩
  intro a ha
  cases a with
  | none => exact .head _
  | some p =>
    refine .tail _ (List.mem_flatMap.mpr ⟨some p,List.mem_flatMap.mpr ⟨g,hg,ha⟩,?_⟩)
    rcases p with ⟨i,_|_⟩ <;> simp [variants]

private theorem follow_mem {base : List Graph} {xs : List Arc}
    (known : ∀ a ∈ xs, a ∈ alphabet base) (a : Arc) : follow xs a ∈ alphabet base := by
  cases a with
  | none => exact .head _
  | some p =>
    rcases p with ⟨i,s⟩
    rw [follow]
    split
    · rename_i j prior eq
      have h := known (some (j,prior)) (List.mem_of_getElem? eq)
      obtain ⟨v,hv,hit⟩ := List.mem_flatMap.mp ((List.mem_cons.mp h).resolve_left (by simp))
      refine .tail _ (List.mem_flatMap.mpr ⟨v,hv,?_⟩)
      cases v with
      | none => contradiction
      | some pair =>
        rcases pair with ⟨k,t⟩
        simp [variants] at hit
        have same : j = k := hit.elim And.left And.left
        cases prior || s <;> simp [variants,same]
    · exact .head _

theorem compose_mem {base : List Graph} {a b : Graph}
    (ha : a ∈ universeOf base) (hb : b ∈ universeOf base) :
    compose a b ∈ universeOf base := by
  obtain ⟨src, _, slots⟩ := mem_universe.mp ha
  obtain ⟨_, ⟨q,hq,dst,len⟩, _⟩ := mem_universe.mp hb
  refine mem_universe.mpr ⟨src, ⟨q,hq,dst, (List.length_map ..).trans len⟩, ?_⟩
  intro x hx
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hx
  exact follow_mem slots y

private def fresh (gs : List Graph) : List Graph :=
  (gs.flatMap fun a => gs.filterMap fun b =>
    if a.dst = b.src ∧ compose a b ∉ gs then some (compose a b) else none).eraseDups

private theorem mem_fresh {g : Graph} {gs : List Graph} :
    g ∈ fresh gs ↔ ∃ a ∈ gs, ∃ b ∈ gs, (a.dst = b.src ∧ compose a b ∉ gs) ∧ compose a b = g := by
  simp [fresh, List.mem_eraseDups]

def missing (all gs : List Graph) := all.filter (fun g => decide (g ∉ gs))

theorem decreases {all gs add : List Graph} {g : Graph} (inAll : g ∈ all)
    (new : g ∉ gs) (inAdd : g ∈ add) :
    (missing all (add ++ gs)).length < (missing all gs).length := by
  have split : missing all (add ++ gs) = missing (missing all gs) add := by
    simp [missing, List.filter_filter]
  rw [split]
  have sub : List.Sublist (missing (missing all gs) add) (missing all gs) := List.filter_sublist
  apply Nat.lt_of_not_ge
  intro le
  have hit : g ∈ missing all gs := List.mem_filter.mpr ⟨inAll,decide_eq_true new⟩
  have removed : g ∉ missing (missing all gs) add := by simp [missing, inAdd]
  exact removed ((sub.eq_of_length_le le).symm ▸ hit)

private def rounds : Nat → List Graph → List Graph
  | 0, gs => gs
  | n+1, gs =>
    let add := fresh gs
    if add.isEmpty then gs else rounds n (add ++ gs)

/-- The least composition-closed collection containing the input graphs.
No identity edges are introduced. -/
def saturate (base : List Graph) : List Graph := rounds (volume base) base

private theorem rounds_mem {a : Graph} {gs : List Graph} (n : Nat)
    (ha : a ∈ gs) : a ∈ rounds n gs := by
  induction n generalizing gs with
  | zero => exact ha
  | succ n ih =>
    rw [rounds]
    split
    · exact ha
    · exact ih (List.mem_append_right _ ha)

theorem mem_saturate {a : Graph} {base : List Graph} (ha : a ∈ base) :
    a ∈ saturate base := rounds_mem _ ha

/-- An invariant of the original edges preserved by composition holds
on every member of the closure. In particular, taking membership in any
closed superset proves leastness. -/
theorem saturate_induction {base : List Graph} {P : Graph → Prop}
    (init : ∀ a ∈ base, P a)
    (step : ∀ a b, P a → P b → a.dst = b.src → P (compose a b)) :
    ∀ a ∈ saturate base, P a := by
  have invariant (n : Nat) (gs : List Graph) (h : ∀ a ∈ gs, P a) :
      ∀ a ∈ rounds n gs, P a := by
    induction n generalizing gs with
    | zero => exact h
    | succ n ih =>
      rw [rounds]
      split
      · exact h
      · apply ih
        intro g hg
        rcases List.mem_append.mp hg with more | old
        · obtain ⟨a,ha,b,hb,⟨ends,_⟩,rfl⟩ := mem_fresh.mp more
          exact step a b (h _ ha) (h _ hb) ends
        · exact h g old
  exact invariant _ base init

private theorem progress {base gs : List Graph} (ok : gs ⊆ universeOf base) :
    fresh gs ⊆ universeOf base := by
  intro g hg
  obtain ⟨a,ha,b,hb,_,rfl⟩ := mem_fresh.mp hg
  exact compose_mem (ok ha) (ok hb)

private theorem productive {base gs : List Graph} (ok : gs ⊆ universeOf base)
    (more : fresh gs ≠ []) :
    (missing (universeOf base) (fresh gs ++ gs)).length <
      (missing (universeOf base) gs).length := by
  obtain ⟨g,hg⟩ := List.exists_mem_of_ne_nil _ more
  have hit := progress ok hg
  obtain ⟨a,_,b,_,⟨_,new⟩,rfl⟩ := mem_fresh.mp hg
  exact decreases hit new hg

private theorem fixed_point {base gs : List Graph} (n : Nat) (ok : gs ⊆ universeOf base)
    (bound : (missing (universeOf base) gs).length ≤ n) :
    fresh (rounds n gs) = [] := by
  induction n generalizing gs with
  | zero =>
    rw [rounds]
    apply Decidable.byContradiction
    intro more
    have drop := productive ok more
    omega
  | succ n ih =>
    rw [rounds]
    split
    · rename_i idle
      exact List.isEmpty_iff.mp idle
    · rename_i more
      have nonempty : fresh gs ≠ [] := fun eq => more (List.isEmpty_iff.mpr eq)
      have drop := productive ok nonempty
      exact ih (List.append_subset.mpr ⟨progress ok, ok⟩) (by omega)

theorem saturate_closed (base : List Graph) {a b : Graph} (ha : a ∈ saturate base)
    (hb : b ∈ saturate base) (matchEnds : a.dst = b.src) : compose a b ∈ saturate base := by
  have stop : fresh (saturate base) = [] :=
    fixed_point _ (base_subset base) (by rw [← volume_eq]; exact List.filter_sublist.length_le)
  apply Decidable.byContradiction
  intro new
  have hit := mem_fresh.mpr ⟨a,ha,b,hb,⟨matchEnds,new⟩,rfl⟩
  rw [stop] at hit
  contradiction

#print axioms mem_saturate
#print axioms saturate_closed
#print axioms saturate_induction
end Risp.HandlerGroup.SizeChange
