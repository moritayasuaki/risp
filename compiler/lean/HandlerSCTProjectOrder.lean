import HandlerSCTProjection
import HandlerSCTFour

/-!
Certify a global optimum using an exact problem on a smaller support.
The projection contributes its whole minimum, and every removed test
costs at least one more decision. A trial on the original roots must
attain that sum. Only the projected search uses balanced partitions.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.ProjectOrder

structure Report where
  answer : Option Space.Result := none
  work : Nat := 0
  peak : Nat := 0
  deriving Repr

/-- Common factors can occur anywhere in the original order. This is
only a way to propose a restriction. Soundness holds for any mask. -/
def common (ds : List BDD) (xs : List Var) (b : Bool) : List Var :=
  xs.filter fun v => ds.all fun d =>
    match cofactor v (!b) d with
    | .leaf _ => true
    | .node .. => false

def check (ds : List BDD) (xs drop : List Var) (b : Bool) : Report :=
  let es := Projection.project ds drop b
  let zs := support es
  if zs.length > xs.length / 2 + 1 then {} else
    let a := Space.solve es zs
    let lower := xs.length + a.cost - zs.length
    let tail := xs.filter fun v => !zs.contains v
    let candidate := a.order ++ tail
    let m := count ds
    let answer :=
      if m = lower then some (Space.Result.mk xs m 0 0)
      else if Sparse.capped ds candidate m = lower then some ⟨candidate,lower,0,0⟩
      else none
    ⟨answer,a.work,a.peak⟩

/-- With no common forcing tests, a restriction can still retain all
of the input's excess decisions. Only invest in an exact projected
search if this inexpensive test succeeds. -/
def maskFor (ds : List BDD) (xs : List Var) : List Var × Bool :=
  let positive := common ds xs true
  let negative := common ds xs false
  let keep := decide (negative.length ≤ positive.length)
  let mask := if keep then positive else negative
  if !mask.isEmpty then (mask,keep) else
    let width := xs.length / 2 + 1
    let head := xs.take (xs.length - width)
    let tail := xs.drop width
    let extra := count ds - xs.length
    let frames := [(tail,true),(tail,false),(head,true),(head,false)]
    (frames.find? fun (drop,b) =>
      let es := Projection.project ds drop b
      decide (extra ≤ count es - (support es).length)).getD ([],false)

def scan (ds : List BDD) (xs : List Var) : Report :=
  let p := maskFor ds xs
  if p.1.isEmpty then {} else check ds xs p.1 p.2

variable {ds : List BDD} {xs : List Var} {a : Space.Result}

theorem minimum (h : Live ds xs) (drop : List Var) (b : Bool) :
    let es := Projection.project ds drop b
    let zs := support es
    let sub := Space.solve es zs
    (sub.order ++ xs.filter (fun v => !zs.contains v)).Perm xs ∧
      ∀ ys, ys.Perm xs → xs.length + sub.cost - zs.length ≤ problem.cost ds ys := by
  intro es zs sub
  obtain ⟨perm,_,best⟩ := Space.optimal (Projection.live h drop b) (support_sorted _)
  have keep := perm.trans (Projection.perm h drop b xs .rfl).symm
  refine ⟨(keep.append_right _).trans (List.filter_append_perm zs.contains xs),?_⟩
  intro ys p
  have le := best _ (Projection.perm h drop b ys p)
  exact Nat.sub_le_iff_le_add.mpr
    (Nat.le_trans (Nat.add_le_add_left le _) (Projection.lower h drop b ys p))

theorem check_optimal (h : Live ds xs) (sorted : xs.Pairwise Before)
    (drop : List Var) (b : Bool) (found : (check ds xs drop b).answer = some a) :
    a.order.Perm xs ∧ a.cost = problem.cost ds a.order ∧
      (∀ ys, ys.Perm xs → a.cost ≤ problem.cost ds ys) ∧ a.work = 0 ∧ a.peak = 0 := by
  have base := baseline h sorted
  obtain ⟨perm,lower⟩ := minimum h drop b
  have le := lower xs .rfl
  dsimp only [check] at found
  split at found
  · contradiction
  dsimp only at found
  split at found
  · rename_i eq
    cases found
    exact ⟨.rfl,base.symm,fun ys p => eq ▸ lower ys p,rfl,rfl⟩
  · rename_i ne
    split at found
    · rename_i eq
      cases found
      rw [Sparse.capped_eq] at eq
      exact ⟨perm,by simp only; omega,lower,rfl,rfl⟩
    · contradiction

theorem optimal (h : Live ds xs) (sorted : xs.Pairwise Before)
    (found : (scan ds xs).answer = some a) :
    a.order.Perm xs ∧ a.cost = problem.cost ds a.order ∧
      (∀ ys, ys.Perm xs → a.cost ≤ problem.cost ds ys) ∧ a.work = 0 ∧ a.peak = 0 := by
  simp only [scan] at found
  split at found
  · contradiction
  · exact check_optimal h sorted _ _ found

/-- The only exact subsearch is on at most floor(n/2)+1 tests. This
bounds its counters even if the full-order test fails. -/
theorem check_bounds (h : Live ds xs) (drop : List Var) (b : Bool) :
    let a := check ds xs drop b
    let n := xs.length
    a.work ≤ 4 * 2^n ∧ a.peak ≤ (n+2) * (3 * (ds.length + ds.length * count ds)) := by
  let es := Projection.project ds drop b
  let zs := support es
  have len : zs.length ≤ xs.length := size_le (Projection.live h drop b).once
    (Projection.subset h drop b)
  simp only [check]
  split
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  · rename_i short
    have lim : 2 * zs.length ≤ 2 + xs.length := by
      change ¬ zs.length > xs.length / 2 + 1 at short
      omega
    constructor
    · have upper := Nat.pow_le_pow_right (by decide : 0 < 2) lim
      rw [Nat.pow_mul,Nat.pow_add] at upper
      exact Nat.le_trans (Space.solve_four es zs) upper
    · exact Nat.le_trans (Space.solve_peak es zs)
        (Nat.mul_le_mul (Nat.add_le_add_right len _) (Nat.mul_le_mul_left _
          (Nat.add_le_add (Projection.length_le ds drop b) (Projection.size h drop b))))

theorem bounds (h : Live ds xs) :
    let a := scan ds xs
    let n := xs.length
    a.work ≤ 4 * 2^n ∧ a.peak ≤ (n+2) * (3 * (ds.length + ds.length * count ds)) := by
  simp only [scan]
  split
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  · exact check_bounds h _ _

#print axioms minimum
#print axioms check_optimal
#print axioms optimal
#print axioms check_bounds
#print axioms bounds
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.ProjectOrder
