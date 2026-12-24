import HandlerSCTPrefix

/-!
Bound the cost of a suffix by trying every first test, charging that
level exactly, then repeating on the reduced forest. At depth zero,
every surviving test and every distinct nonterminal root needs a
decision. The caller uses depth two on an affordable frontier.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Lookahead

open Space

/-- Retain only the cheapest lower bound encountered so far. -/
private def scan (charge : Var → Nat) : Nat → List Var → Nat
  | best, [] => best
  | best, v :: vs => scan charge (min best (charge v)) vs

def bound (ds : List BDD) (xs : List Var) : Nat → Nat
  | 0 => problem.bound ds xs
  | k+1 =>
    let charge := fun w =>
      let level := problem.step ds w
      level.1 + bound level.2 (xs.erase w) k
    match xs with
    | [] => 0
    | v :: vs => scan charge (charge v) vs

variable {ds : List BDD} {xs ys : List Var}

private theorem scan_le (charge : Var → Nat) (best : Nat) (xs : List Var) :
    scan charge best xs ≤ best ∧ ∀ v ∈ xs, scan charge best xs ≤ charge v := by
  induction xs generalizing best with
  | nil => exact ⟨Nat.le_refl _,by simp⟩
  | cons v vs ih =>
    rw [scan]
    obtain ⟨small,all⟩ := ih (min best (charge v))
    refine ⟨Nat.le_trans small (Nat.min_le_left ..),?_⟩
    intro w mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact Nat.le_trans small (Nat.min_le_right ..)
    · exact all w later

theorem lower (h : Live ds xs) (p : ys.Perm xs) (fuel : Nat) :
    bound ds xs fuel ≤ problem.cost ds ys := by
  induction fuel generalizing ds xs ys with
  | zero => exact h.bound p
  | succ k ih =>
    cases xs with
    | nil => exact Nat.zero_le _
    | cons v vs =>
      cases ys with
      | nil => simp at p
      | cons w ws =>
        let charge := fun x =>
          let level := problem.step ds x
          level.1 + bound level.2 ((v :: vs).erase x) k
        have mem := p.subset List.mem_cons_self
        have front := List.perm_cons_erase mem
        have tail := (p.trans front).cons_inv
        have le : bound ds (v :: vs) (k+1) ≤ charge w := by
          obtain ⟨small,all⟩ := scan_le charge (charge v) vs
          rcases List.mem_cons.mp mem with rfl | later
          · exact small
          · exact all w later
        apply Nat.le_trans le
        simp only [charge,Problem.cost,problem_step]
        exact Nat.add_le_add_left (ih (h.perm front.symm).step tail) _

/-- One split per available test, plus all its descendant splits.
The empty suffix and depth zero need no splits. -/
def visits (xs : List Var) : Nat → Nat
  | 0 => 0
  | k+1 => (xs.map fun v => 1 + visits (xs.erase v) k).sum

private theorem uniform {α : Type} (xs : List α) (f : α → Nat) (n : Nat)
    (eq : ∀ v ∈ xs, f v = n) : (xs.map f).sum = xs.length * n := by
  induction xs with
  | nil => simp
  | cons v vs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,eq v List.mem_cons_self,
      ih (fun w mem => eq w (List.mem_cons_of_mem _ mem)),Nat.add_comm]

def splits (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => n * (1 + splits (n-1) k)

theorem visits_eq (xs : List Var) (fuel : Nat) :
    visits xs fuel = splits xs.length fuel := by
  induction fuel generalizing xs with
  | zero => rfl
  | succ k ih =>
    rw [visits,splits]
    apply uniform
    intro v mem
    rw [ih,List.length_erase_of_mem mem]

theorem visits_two (xs : List Var) : visits xs 2 = xs.length * xs.length := by
  rw [visits_eq]
  cases xs <;> simp [splits,Nat.add_comm]

/-- A descent of length at most k can multiply root count by at most
2^k. Every stored cofactor has at most m decisions. -/
theorem space {m : Nat} (small : Small m ds) {fuel : Nat} (len : ys.length ≤ fuel) :
    (finish ds ys).length ≤ 2^fuel * ds.length ∧
      count (finish ds ys) ≤ 2^fuel * ds.length * m := by
  have width : (finish ds ys).length ≤ 2^fuel * ds.length := by
    clear small
    induction ys generalizing ds fuel with
    | nil =>
      have pos : 1 ≤ 2^fuel := Nat.pow_pos (by decide)
      simpa only [finish,Nat.one_mul] using Nat.mul_le_mul_right ds.length pos
    | cons v vs ih =>
      cases fuel with
      | zero => simp at len
      | succ k =>
        rw [finish,Nat.pow_succ,Nat.mul_assoc]
        exact Nat.le_trans (ih (Nat.le_of_succ_le_succ len))
          (Nat.mul_le_mul_left _ (step_double ..))
  exact ⟨width,Nat.le_trans (small.finish ys).forest (Nat.mul_le_mul_right _ width)⟩

/-- Apply depth two only beyond a prefix that fits the original
budget. This bound also covers the last split in a failed search. -/
theorem resources (h : Live ds xs) (front rest : List Var)
    (afford : problem.cost ds front ≤ count ds) :
    visits rest 2 = rest.length * rest.length ∧
      ∀ path : List Var, path.length ≤ 2 →
        (finish (finish ds front) path).length ≤ 4 * (ds.length + count ds) ∧
        count (finish (finish ds front) path) ≤ 4 * (ds.length + count ds) * count ds := by
  refine ⟨visits_two _,?_⟩
  intro path len
  have width := (prefix_space h.red front afford).1
  obtain ⟨a,b⟩ := space ((small_start h.red).finish front) len
  have le := Nat.mul_le_mul_left 4 width
  exact ⟨Nat.le_trans a le,Nat.le_trans b (Nat.mul_le_mul_right _ le)⟩

#print axioms lower
#print axioms visits_two
#print axioms resources
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Lookahead
