import HandlerSCTMatching

/-!
Bounds from counting incidences between a list of items and a family
of groups. An item may appear more than once unless stated otherwise.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Incidence

private theorem incidence {α β : Type} (items : List α) (groups : List β)
    (hit : α → β → Bool) (k : Nat)
    (enough : ∀ a ∈ items, k ≤ groups.countP (hit a)) :
    k * items.length ≤ (groups.map fun g => items.countP (fun a => hit a g)).sum := by
  induction items with
  | nil => simp
  | cons a xs ih =>
    have add :
        (groups.map fun g => (a :: xs).countP (fun b => hit b g)).sum =
          (groups.map fun g => xs.countP (fun b => hit b g)).sum + groups.countP (hit a) := by
      clear ih enough
      induction groups with
      | nil => simp
      | cons g gs tail =>
        rw [List.map_cons,List.sum_cons,tail,List.map_cons,List.sum_cons,
          List.countP_cons,List.countP_cons]
        omega
    rw [add,List.length_cons,Nat.mul_succ]
    exact Nat.add_le_add (ih (fun b hb => enough b (by simp [hb]))) (enough a List.mem_cons_self)

private theorem occurrences {α : Type} [DecidableEq α] (items pool : List α)
    (nd : pool.Nodup) (sub : items ⊆ pool) :
    items.length ≤ (pool.map fun a => items.count a).sum := by
  have visits := incidence items pool (fun a b => a == b) 1 (by
    intro a ha
    simp only [BEq.comm (a := a)]
    change 1 ≤ pool.count a
    rw [nd.count,if_pos (sub ha)]
    exact Nat.le_refl _)
  rw [Nat.one_mul] at visits
  exact visits

/-- Count distinct items once and repeated items once more. -/
theorem repeats {α : Type} [DecidableEq α] (items pool : List α) (nd : pool.Nodup)
    (sub : items ⊆ pool) (twice : ∀ a ∈ pool, items.count a ≤ 2) :
    items.length ≤ (pool.filter fun a => decide (1 ≤ items.count a)).length +
      (pool.filter fun a => decide (2 ≤ items.count a)).length := by
  refine Nat.le_trans (occurrences items pool nd sub) ?_
  clear nd sub
  induction pool with
  | nil => simp
  | cons a xs ih =>
    have small := twice a List.mem_cons_self
    have tail := ih (fun b hb => twice b (by simp [hb]))
    simp only [List.map_cons,List.sum_cons,← List.countP_eq_length_filter,List.countP_cons,
      decide_eq_true_eq] at tail ⊢
    split <;> split <;> omega

/-- At most three occurrences of each distinct item. -/
theorem units {α : Type} [DecidableEq α] (items pool : List α) (nd : pool.Nodup)
    (sub : items ⊆ pool) (cap : ∀ a ∈ pool, items.count a ≤ 3) :
    items.length ≤ 3 * (pool.filter fun a => decide (1 ≤ items.count a)).length := by
  refine Nat.le_trans (occurrences items pool nd sub) ?_
  clear nd sub
  induction pool with
  | nil => simp
  | cons a xs ih =>
    have small := cap a List.mem_cons_self
    have tail := ih (fun b hb => cap b (by simp [hb]))
    simp only [List.map_cons,List.sum_cons,← List.countP_eq_length_filter,List.countP_cons,
      decide_eq_true_eq] at tail ⊢
    split <;> omega

/-- Every chosen item occupies at least three groups. Each group
contains at most one chosen item, even if it repeats that item. -/
theorem pack {α : Type} [DecidableEq α] (items : List α) (groups : List (List α))
    (nd : items.Nodup) (enough : ∀ a ∈ items, 3 ≤ groups.countP (fun g => g.contains a))
    (excl : ∀ g ∈ groups, ∀ a ∈ items, a ∈ g → ∀ b ∈ items, b ∈ g → a = b) :
    3 * items.length ≤ groups.length := by
  refine Nat.le_trans (incidence items groups (fun a g => g.contains a) 3 enough) ?_
  clear enough
  induction groups with
  | nil => simp
  | cons g gs ih =>
    have tail := ih (fun h hh => excl h (by simp [hh]))
    have one : items.countP (fun a => g.contains a) ≤ 1 := by
      rw [List.countP_eq_length_filter]
      have once := nd.filter (fun a => g.contains a)
      generalize eq : items.filter (fun a => g.contains a) = ys at once ⊢
      cases ys with
      | nil => simp
      | cons a ys =>
        cases ys with
        | nil => simp
        | cons b ys =>
          have both (x) (hx : x ∈ a :: b :: ys) : x ∈ items ∧ x ∈ g := by
            rw [← eq] at hx
            simpa using hx
          obtain ⟨ia,ga⟩ := both a (by simp)
          obtain ⟨ib,gb⟩ := both b (by simp)
          have same := excl g List.mem_cons_self a ia ga b ib gb
          exact ((List.nodup_cons.mp once).1 (by simp [same])).elim
    rw [List.map_cons,List.sum_cons,List.length_cons]
    omega

/-- A choice can occur only in rows that offer it. -/
theorem count_le {α : Type} [DecidableEq α] (rs : List α) (f : α → α)
    (opts : α → List α) (c : α) (mem : ∀ d ∈ rs, f d ∈ opts d) :
    (rs.map f).count c ≤ (rs.filter fun d => (opts d).contains c).length := by
  rw [List.count_eq_countP,List.countP_map,← List.countP_eq_length_filter]
  apply List.countP_mono_left
  intro d hd eq
  have same : f d = c := beq_iff_eq.mp eq
  exact List.contains_iff_mem.mpr (same ▸ mem d hd)

private theorem chosen {α : Type} [DecidableEq α] (items pool : List α) :
    (pool.filter fun a => decide (1 ≤ items.count a)) ⊆ items := by
  intro a ha
  exact List.count_pos_iff.mp (of_decide_eq_true (List.mem_filter.mp ha).2)

/-- Every root, distinct first choice and distinct second choice costs
one decision. The two multiplicity bounds give a minimum for each set. -/
theorem total {α : Type} [DecidableEq α] (rs ps qs costs : List α) (f g : α → α)
    (rn : rs.Nodup) (pn : ps.Nodup) (qn : qs.Nodup)
    (rp : ∀ a ∈ ps, a ∉ rs) (rq : ∀ a ∈ qs, a ∉ rs) (pq : ∀ a ∈ qs, a ∉ ps)
    (paid : rs ⊆ costs) (first : rs.map f ⊆ costs) (second : rs.map g ⊆ costs)
    (p : rs.map f ⊆ ps) (q : rs.map g ⊆ qs)
    (twice : ∀ a ∈ ps, (rs.map f).count a ≤ 2)
    (thrice : ∀ a ∈ qs, (rs.map g).count a ≤ 3) (m : Nat)
    (le : 3 * (ps.filter fun c => decide (2 ≤ (rs.map f).count c)).length ≤ m) :
    rs.length + (rs.length - m/3) + ((rs.length + 2) / 3) ≤ costs.length := by
  let left := ps.filter fun c => decide (1 ≤ (rs.map f).count c)
  let right := qs.filter fun c => decide (1 ≤ (rs.map g).count c)
  have distinct : (rs ++ left ++ right).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨rn,pn.filter _,?_⟩,qn.filter _,?_⟩
    · rintro a ha _ hb rfl
      exact rp a (List.mem_filter.mp hb).1 ha
    · rintro a ha _ hb rfl
      have inq := (List.mem_filter.mp hb).1
      exact (List.mem_append.mp ha).elim (rq a inq) (fun h => pq a inq (List.mem_filter.mp h).1)
  have included : rs ++ left ++ right ⊆ costs := by
    intro a ha
    rcases List.mem_append.mp ha with prior|last
    · rcases List.mem_append.mp prior with root|mid
      · exact paid root
      · exact first (chosen _ _ mid)
    · exact second (chosen _ _ last)
  have bound := size_le distinct included
  have l := repeats _ _ pn p twice
  have r := units _ _ qn q thrice
  simp only [List.length_map,List.length_append,left,right] at bound l r
  omega

#print axioms repeats
#print axioms units
#print axioms pack
#print axioms count_le
#print axioms total
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Incidence
