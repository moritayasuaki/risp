import HandlerSCTBaseline
import HandlerSCTShannon
import HandlerSCTRestrictionSize

/-!
Certify a price without searching any order. Compare the two mixed
cofactors of each root at each pair of tests. Equal results mean
that interchanging these tests preserves the function. The proof
lifts this to equality of the densely relabelled diagrams, so shared
nodes are counted correctly even when there are several roots.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Symmetry

def check (ds : List BDD) (xs : List Var) :=
  ds.all fun d => xs.all fun v =>
    let lo := cofactor v false d
    let hi := cofactor v true d
    xs.all fun w => v == w || cofactor w true lo == cofactor w false hi

variable {ds : List BDD} {xs ys : List Var} {d : BDD} {x v w : Var}

private def Symmetric (d : BDD) (xs : List Var) :=
  ∀ v ∈ xs, ∀ w ∈ xs, v ≠ w →
    cofactor w true (cofactor v false d) = cofactor w false (cofactor v true d)

private theorem commute (hd : Reduced d) (ne : v ≠ w) (b c : Bool) :
    cofactor w c (cofactor v b d) = cofactor v b (cofactor w c d) := by
  apply canonical (cofactor_reduced _ _ (cofactor_reduced _ _ hd))
    (cofactor_reduced _ _ (cofactor_reduced _ _ hd))
  intro f
  rw [cofactor_eval _ _ (cofactor_reduced _ _ hd),
    cofactor_eval _ _ (cofactor_reduced _ _ hd),cofactor_eval _ _ hd,
    cofactor_eval _ _ hd,assign_comm ne]

private theorem preserved (hd : Reduced d) (nd : (x :: xs).Nodup)
    (sym : Symmetric d (x :: xs)) (b : Bool) :
    Symmetric (cofactor x b d) xs := by
  intro v hv w hw ne
  have vx : x ≠ v := fun e => (List.nodup_cons.mp nd).1 (e.symm ▸ hv)
  have wx : x ≠ w := fun e => (List.nodup_cons.mp nd).1 (e.symm ▸ hw)
  have eq := sym v (.tail _ hv) w (.tail _ hw) ne
  rw [commute hd vx,commute hd vx,commute (cofactor_reduced _ _ hd) wx,
    commute (cofactor_reduced _ _ hd) wx,eq]

private theorem same (p : ys.Perm xs) (hd : Reduced d) (nd : xs.Nodup)
    (sym : Symmetric d xs) (i : Nat) :
    build i ys d = build i xs d := by
  induction p generalizing d i with
  | nil => rfl
  | cons x _ ih =>
    rw [build,build]
    rw [ih (cofactor_reduced x false hd) (List.nodup_cons.mp nd).2
          (preserved hd nd sym _) _, ih (cofactor_reduced x true hd)
          (List.nodup_cons.mp nd).2 (preserved hd nd sym _) _]
  | swap v w zs =>
    have ne : v ≠ w := fun e => (List.nodup_cons.mp nd).1 (by simp [e])
    have eq := sym v List.mem_cons_self w (List.mem_cons_of_mem _ List.mem_cons_self) ne
    simp only [build,commute hd ne.symm,eq]
  | trans p q ih jh =>
    have step : Symmetric d _ := fun v hv w hw => sym v (q.subset hv) w (q.subset hw)
    exact (ih hd (q.symm.nodup nd) step i).trans (jh hd nd sym i)

theorem invariant (h : Live ds xs) (ok : check ds xs = true) (p : ys.Perm xs) :
    problem.cost ds ys = problem.cost ds xs := by
  rw [cost_eq (h.perm p) 0,cost_eq h 0]
  apply congrArg count
  apply List.map_congr_left
  intro d mem
  apply same p (h.red _ mem) h.once
  intro v hv w hw ne
  have row := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok d mem) v hv) w hw
  simpa [ne] using row

theorem price (h : Live ds xs) (sorted : xs.Pairwise Before)
    (ok : check ds xs = true) (p : ys.Perm xs) : problem.cost ds ys = count ds :=
  (invariant h ok p).trans (baseline h sorted)

theorem optimal (h : Live ds xs) (sorted : xs.Pairwise Before)
    (ok : check ds xs = true) (p : ys.Perm xs) : count ds ≤ problem.cost ds ys :=
  Nat.le_of_eq (price h sorted ok p).symm

/-- Charge the whole inner scan at every level, including all tests
skipped on early exit and the diagonal comparisons. -/
def comparisons (ds : List BDD) (xs : List Var) :=
  (ds.map fun _ => (xs.map fun _ => xs.length).sum).sum

private theorem constant {α : Type} (xs : List α) (n : Nat) :
    (xs.map fun _ => n).sum = xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

/-- Per checked root the scan keeps its two first cofactors and
compares two second cofactors at a time. None is larger than the
initial DAG, regardless of the outcome. -/
theorem resources (h : Live ds xs) :
    comparisons ds xs = ds.length * (xs.length * xs.length) ∧
      ∀ d ∈ ds, ∀ v w b c, count [cofactor v b d] ≤ count ds ∧
        count [cofactor w c (cofactor v b d)] ≤ count ds := by
  refine ⟨by simp only [comparisons,constant],?_⟩
  intro d hd v w b c
  have first := Nat.le_trans (Space.cofactor_size v b (h.red _ hd)) (Space.size_mono hd)
  exact ⟨first,Nat.le_trans (Space.cofactor_size w c (cofactor_reduced _ _ (h.red _ hd))) first⟩

#print axioms resources
#print axioms invariant
#print axioms price
#print axioms optimal
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Symmetry
