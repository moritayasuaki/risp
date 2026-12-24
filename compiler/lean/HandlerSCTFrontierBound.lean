import HandlerSCTMatching
import HandlerSCTLookahead

/-!
After paying for an affordable prefix, all distinct nonterminal
residual roots must be paid for. Disjoint claims can also force
additional children, regardless of the suffix order. Discard this
frontier before descending to another prefix.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Frontier

open Space

/-- Keep the one-node-per-test bound on an exhausted budget. The price
gate is essential: constructing an arbitrary frontier can be exponential.
The caller passes the capped prefix price already computed. -/
def bound (ds : List BDD) (front rest : List Var) (c : Nat) (cap : Nat := count ds) : Nat :=
  if rest.isEmpty || count ds ≤ c + rest.length then rest.length
  else
    let es := finish ds front
    let r := (Matching.decisions es).length
    if count ds ≤ c + r then r
    else
      let cheap := max rest.length (r + (Matching.late es rest).length)
      if cap ≤ c + cheap then cheap
      else max cheap (Lookahead.bound es rest 2)

theorem nil (ds : List BDD) (front : List Var) (c cap : Nat) :
    bound ds front [] c cap = 0 := by simp [bound]

variable {ds : List BDD} {xs front rest tail : List Var}

theorem lower (h : Live ds xs) (p : (front ++ rest).Perm xs) (pt : tail.Perm rest)
    (cap : Nat) :
    Sparse.price ds front + bound ds front rest (Sparse.price ds front) cap ≤
      problem.cost ds (front ++ tail) := by
  have live := finish_live (h.perm p)
  have size := (live.perm pt).lower
  rw [pt.length_eq] at size
  have pay := Matching.lower live pt
  rw [cost_append]
  refine Nat.add_le_add (by rw [Sparse.price,Sparse.capped_eq]; exact Nat.min_le_right ..) ?_
  simp only [bound]
  split
  · exact size
  split
  · exact Nat.le_trans (Nat.le_add_right _ _) pay
  · split
    · exact Nat.max_le.mpr ⟨size,pay⟩
    · exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨size,pay⟩,Lookahead.lower live pt 2⟩

/-- The early price gate ensures the two-level scan only runs
after an affordable prefix, even when the input order is suboptimal. -/
theorem lookahead_resources (h : Live ds xs) (p : (front ++ rest).Perm xs)
    (pass : Sparse.price ds front + rest.length < count ds) :
    Lookahead.visits rest 2 ≤ xs.length * xs.length ∧
    ∀ path : List Var, path.length ≤ 2 →
      (finish (finish ds front) path).length ≤ 4 * (ds.length + count ds) ∧
      count (finish (finish ds front) path) ≤ 4 * (ds.length + count ds) * count ds := by
  have len := p.length_eq
  rw [List.length_append] at len
  rw [Sparse.price,Sparse.capped_eq] at pass
  obtain ⟨eq,small⟩ := Lookahead.resources h front rest (by omega)
  exact ⟨eq.symm ▸ Nat.mul_le_mul (by omega : rest.length ≤ xs.length) (by omega),small⟩

/-- Every recomputed level, including the endpoint, fits in the same
width bound as a capped price. Matching keeps at most one claim per
residual root, with at most n labels per claim. -/
theorem resources (h : Live ds xs) (p : (front ++ rest).Perm xs)
    (pass : Sparse.price ds front + rest.length < count ds) :
    let es := finish ds front
    let bs := Matching.claims es rest
    let width := ds.length + count ds
    es.length ≤ width ∧ bs.length ≤ width ∧
      (∀ b ∈ bs, b.length ≤ xs.length) ∧ (Matching.late es rest).length ≤ width ∧
      ∀ l r, l ++ r = front → (finish ds l).length ≤ width ∧
        count (finish ds l) ≤ width * count ds ∧
        ∀ v, count (problem.step (finish ds l) v).2 ≤ 2 * width * count ds := by
  intro es bs width
  rw [Sparse.price,Sparse.capped_eq] at pass
  have len := p.length_eq
  rw [List.length_append] at len
  have cost : problem.cost ds front ≤ count ds := by omega
  have roots := (prefix_space h.red front cost).1
  obtain ⟨few,short,packed⟩ := Matching.resources es rest
  have claims : bs.length ≤ width :=
    Nat.le_trans few (Nat.le_trans (List.length_filter_le ..) roots)
  refine ⟨roots,claims,fun b mem => Nat.le_trans (short b mem) (by omega),
    Nat.le_trans packed claims,?_⟩
  intro l r split
  rw [← split,cost_append] at cost
  exact prefix_space h.red l (by omega)

#print axioms lower
#print axioms lookahead_resources
#print axioms resources
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Frontier
