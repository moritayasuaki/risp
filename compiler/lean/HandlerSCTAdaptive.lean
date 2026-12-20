import HandlerSCTSparseSpace
import HandlerSCTFactorBound

/-!
Try a sparse prefix table on a connected support. If it fills, discard
it and use the polynomial-space midpoint solver. Independent roots keep
the smaller component searches. No partial DP result becomes a witness.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Adaptive

structure Stats where
  subsets : Nat := 0
  repairs : Nat := 0
  complete : Bool := false
  deriving Repr

structure Report extends toIndependent : Independent.Result where
  stats : Stats
  deriving Repr

/-- At most n(M+1) key/order pairs, each at most n variables long. -/
def capacity (n m : Nat) := n * (m + 1)

def connected (ds : List BDD) (xs : List Var) :=
  xs.all (Independent.partition ds xs).pick

def solve (ds : List BDD) (xs : List Var) : Report :=
  let m := count ds
  if xs.length < m ∧ connected ds xs = true then
    let s := Sparse.run ds xs (capacity xs.length m)
    if s.overflow then
      ⟨Independent.solve ds xs,⟨s.visits,s.table.size,false⟩⟩
    else
      ⟨⟨Sparse.answer ds xs s,xs.length⟩,⟨s.visits,s.table.size,true⟩⟩
  else ⟨Independent.solve ds xs,{}⟩

variable {ds : List BDD} {xs : List Var}

theorem optimal (h : Live ds xs) (sorted : xs.Pairwise Before) :
    let a := solve ds xs
    a.order.Perm xs ∧ a.cost = problem.cost ds a.order ∧
      ∀ ys, ys.Perm xs → a.cost ≤ problem.cost ds ys := by
  simp only [solve]
  split
  · split
    · exact Independent.optimal h sorted
    · rename_i no
      exact Sparse.optimal h sorted (Bool.eq_false_iff.mpr no)
  · exact Independent.optimal h sorted

structure Bounds (a : Report) (n r m : Nat) : Prop where
  balanced : Independent.Bounds a.toIndependent n (r+m)
  subsets : a.stats.subsets ≤ 2^n
  repairs : a.stats.repairs ≤ capacity n m
  sparse : a.stats.complete = true → a.work = 0 ∧ a.stats.subsets + a.work ≤ 2^n

theorem bounds (h : Live ds xs) :
    Bounds (solve ds xs) xs.length ds.length (count ds) := by
  have visits := Sparse.visits_bound ds xs (capacity xs.length (count ds))
  have size := (Sparse.run_spec h (capacity xs.length (count ds))).1.size
  simp only [solve]
  split
  · split
    · exact ⟨Independent.bounds h,visits,size,by simp⟩
    · exact ⟨⟨Nat.le_refl _,Nat.zero_le _,fun _ _ _ => by simp [Sparse.answer],
        Nat.zero_le _⟩,visits,size,fun _ => ⟨rfl,visits⟩⟩
  · exact ⟨Independent.bounds h,Nat.zero_le _,Nat.zero_le _,by simp⟩

/-- The number of connected groups can be one. It suffices that the
prefixes with a strict price improvement fit the polynomial capacity. -/
theorem connected_two (h : Live ds xs) (one : connected ds xs = true)
    (room : xs.length < count ds)
    (fits : Sparse.Fits ds xs (capacity xs.length (count ds))) :
    let a := solve ds xs
    a.stats.complete = true ∧ a.work = 0 ∧ a.stats.subsets + a.work ≤ 2^xs.length := by
  have ok := (Sparse.run_spec h _).1.fits fits
  have success : (solve ds xs).stats.complete = true := by simp [solve,one,room,ok]
  exact ⟨success,(bounds h).sparse success⟩

/-- Input families for which every order of a given prefix has the
same cost require zero exceptions, regardless of support overlap. -/
theorem invariant_fits
    (same : ∀ ys, ys.Sublist xs → ∀ zs, zs.Perm ys → problem.cost ds zs = problem.cost ds ys)
    (limit : Nat) : Sparse.Fits ds xs limit := by
  refine ⟨[],Nat.zero_le _,?_⟩
  rintro ys sub ⟨zs,p,lt⟩
  rw [same ys sub zs p] at lt
  exact (Nat.lt_irrefl _ lt).elim

/-- A diagram with enough existing decisions can afford every key.
There is no additional assumption on dependencies or on the prices. -/
theorem dense_fits (h : 2^xs.length ≤ capacity xs.length (count ds)) :
    Sparse.Fits ds xs (capacity xs.length (count ds)) := by
  obtain ⟨keys,size,all⟩ := DP.sublist_cover xs
  exact ⟨keys,size ▸ h,fun ys sub _ => all ys sub⟩

#print axioms dense_fits
#print axioms optimal
#print axioms bounds
#print axioms connected_two
#print axioms invariant_fits
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Adaptive
