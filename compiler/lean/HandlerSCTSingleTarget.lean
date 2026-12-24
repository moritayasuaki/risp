import HandlerSCTOrderOracle

/-! The decision version for one live reduced root. The input order
witnesses the budget ceiling. Only essential tests count. -/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.SingleTarget

structure Query where
  root : BDD
  tests : List Var
  bound : Nat
  live : Live [root] tests
  sorted : tests.Pairwise Before
  compact : count [root] ≤ 14 * tests.length
  cap : bound ≤ count [root]

def Yes (q : Query) : Prop :=
  ∃ ys, ys.Perm q.tests ∧ problem.cost [q.root] ys ≤ q.bound

theorem decide_by_order (q : Query) {ys : List Var} (p : ys.Perm q.tests)
    (best : ∀ zs, zs.Perm q.tests → problem.cost [q.root] ys ≤ problem.cost [q.root] zs) :
    Yes q ↔ Sparse.capped [q.root] ys (count [q.root]) ≤ q.bound := by
  rw [Sparse.capped_eq]
  have le := best q.tests .rfl
  rw [baseline q.live q.sorted] at le
  rw [Nat.min_eq_right le]
  exact ⟨fun ⟨_,perm,h⟩ => Nat.le_trans (best _ perm) h, fun h => ⟨ys,p,h⟩⟩

#print axioms decide_by_order
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.SingleTarget
