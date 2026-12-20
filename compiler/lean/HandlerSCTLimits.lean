import HandlerSCTDivideSound
import HandlerSCTRestrictionSize

/-!
A prefix with affordable level charges leaves at most one additional
residual per charge. Every residual DAG is bounded by the size of the
original forest. This also covers the temporary children of the last
test tried, even when their charge rules out the candidate.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Space

variable {ds : List BDD} {m : Nat}

def Small (m : Nat) (ds : List BDD) : Prop :=
  (∀ d ∈ ds, Reduced d) ∧ ∀ d ∈ ds, count [d] ≤ m

theorem small_start (red : ∀ d ∈ ds, Reduced d) : Small (count ds) ds :=
  ⟨red,fun _ hd => size_mono hd⟩

theorem Small.step (h : Small m ds) (v : Var) : Small m (problem.step ds v).2 := by
  refine ⟨?_,step_size h.1 h.2 v⟩
  rw [problem_step]
  intro e he
  obtain ⟨d,hd,b,rfl⟩ := (mem_advance h.1).mp he
  exact cofactor_reduced v b (h.1 d hd)

theorem Small.finish (h : Small m ds) (xs : List Var) : Small m (Space.finish ds xs) := by
  induction xs generalizing ds with
  | nil => exact h
  | cons v vs ih => exact ih (h.step v)

theorem Small.forest (h : Small m ds) : count ds ≤ ds.length * m :=
  forest_size h.2

theorem finish_width (ds : List BDD) (xs : List Var) :
    (finish ds xs).length ≤ ds.length + problem.cost ds xs := by
  induction xs generalizing ds with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    rw [finish,Problem.cost]
    have := step_width ds v
    specialize ih (problem.step ds v).2
    omega

theorem step_double (ds : List BDD) (v : Var) :
    (problem.step ds v).2.length ≤ 2 * ds.length := by
  apply Nat.le_trans (step_width ds v)
  rw [problem_step,Nat.two_mul]
  exact Nat.add_le_add_left (List.length_filter_le _ _) _

theorem prefix_space (h : ∀ d ∈ ds, Reduced d) (xs : List Var)
    (afford : problem.cost ds xs ≤ count ds) :
    let es := finish ds xs
    es.length ≤ ds.length + count ds ∧
    count es ≤ (ds.length + count ds) * count ds ∧
    ∀ v, count (problem.step es v).2 ≤ 2 * (ds.length + count ds) * count ds := by
  intro es
  have small := (small_start h).finish xs
  have width : es.length ≤ ds.length + count ds :=
    Nat.le_trans (finish_width ds xs) (Nat.add_le_add_left afford _)
  refine ⟨width,Nat.le_trans small.forest (Nat.mul_le_mul_right _ width),?_⟩
  intro v
  exact Nat.le_trans (small.step v).forest (Nat.mul_le_mul_right _
    (Nat.le_trans (step_double es v) (Nat.mul_le_mul_left _ width)))

#print axioms Small.finish
#print axioms prefix_space
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Space
