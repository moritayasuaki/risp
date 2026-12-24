import HandlerSCTDivide
import HandlerSCTBaseline

/-!
A bounded call returns a realizing order and the exact frontier following
that order when it improves the ceiling. At the ceiling it proves that
no cheaper order exists. This also justifies skipping the right call.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Space

variable {ds : List BDD} {xs l r tail : List Var} {limit : Nat}

def Valid (ds : List BDD) (xs : List Var) (limit : Nat) (p : Pick) : Prop :=
  p.price ≤ limit ∧ (p.price < limit →
    p.order.Perm xs ∧ p.price = problem.cost ds p.order ∧ p.rest = finish ds p.order)

def Correct (ds : List BDD) (xs : List Var) (limit : Nat) (a : Report) : Prop :=
  Valid ds xs limit a.toPick ∧ ∀ ys, ys.Perm xs → a.price ≤ problem.cost ds ys

private theorem stop_valid (ds : List BDD) (xs : List Var) (limit : Nat) :
    Valid ds xs limit (stop limit ds.length).toPick :=
  ⟨Nat.le_refl _,fun lt => (Nat.lt_irrefl _ lt).elim⟩

/-- Transfer a minimum for the right half to any order of the left
half. Changing the prefix can change its cost, but never the suffix cost. -/
private theorem join_lower {a b : Report}
    (h : Live ds (l ++ tail))
    (left : Correct ds l limit a) (ok : a.price < limit)
    {cap : Nat} (right : Correct a.rest r cap b)
    (u v : List Var) (pu : u.Perm l) (pv : v.Perm r) :
    a.price + b.price ≤ problem.cost ds (u ++ v) := by
  obtain ⟨perm,_,endpoints⟩ := left.1.2 ok
  have e := right.2 v pv
  rw [endpoints,suffix_cost h perm,← suffix_cost h pu] at e
  rw [cost_append]
  exact Nat.add_le_add (left.2 _ pu) e

private theorem trial_spec (f : Solver) (h : Live ds (xs ++ tail))
    (p : (l ++ r).Perm xs)
    (left : ∀ cap, Correct ds l cap (f ds l cap))
    (right : ∀ es, Live es (r ++ tail) → ∀ cap, Correct es r cap (f es r cap))
    (old : Report) (valid : Valid ds xs limit old.toPick) :
    let out := trial f ds l r old
    Valid ds xs limit out.toPick ∧ out.price ≤ old.price ∧
      ∀ u v, u.Perm l → v.Perm r → out.price ≤ problem.cost ds (u ++ v) := by
  have live : Live ds (l ++ (r ++ tail)) := by
    rw [← List.append_assoc]
    exact h.perm (p.append_right _)
  unfold trial
  dsimp only
  split
  · rename_i tight
    refine ⟨valid,Nat.le_refl _,?_⟩
    intro u v pu pv
    have lower := segment_lower (h.perm (((pu.append pv).trans p).append_right tail))
    rw [List.length_append,pu.length_eq,pv.length_eq] at lower
    exact Nat.le_trans tight lower
  · let a := f ds l (old.price - r.length)
    have fst : Correct ds l (old.price - r.length) a := left _
    split
    · rename_i failed
      refine ⟨valid,Nat.le_refl _,?_⟩
      intro u v pu pv
      have lower := segment_lower (finish_live
        (live.perm (pu.append (pv.append_right tail))))
      rw [pv.length_eq] at lower
      rw [cost_append]
      exact Nat.le_trans (Nat.sub_le_iff_le_add.mp (Nat.le_trans failed (fst.2 u pu)))
        (Nat.add_le_add_left lower _)
    · rename_i pass
      have ok : a.price < old.price - r.length := Nat.lt_of_not_ge pass
      obtain ⟨perm,cost,ends⟩ := fst.1.2 ok
      have after : Live a.rest (r ++ tail) := by
        rw [ends]
        exact finish_live (live.perm (perm.append_right _))
      let b := f a.rest r (old.price - a.price)
      have snd : Correct a.rest r (old.price - a.price) b := right _ after _
      have lower := join_lower live fst ok snd
      split
      · rename_i cheaper
        have cheap : b.price < old.price - a.price := cheaper
        obtain ⟨ord,score,done⟩ := snd.1.2 cheap
        have lt : a.price + b.price ≤ old.price := by omega
        refine ⟨⟨Nat.le_trans lt valid.1,fun _ => ⟨(perm.append ord).trans p,?_,?_⟩⟩,lt,lower⟩
        · change a.price + b.price = problem.cost ds (a.order ++ b.order)
          rw [cost_append,cost,score,ends]
        · change b.rest = finish ds (a.order ++ b.order)
          rw [finish_append,done,ends]
      · rename_i failed
        have ge : old.price - a.price ≤ b.price := Nat.le_of_not_gt failed
        exact ⟨valid,Nat.le_refl _,fun u v pu pv =>
          Nat.le_trans (show old.price ≤ a.price + b.price by omega) (lower u v pu pv)⟩

theorem run_correct (fuel : Nat) (len : xs.length < fuel)
    (h : Live ds (xs ++ tail)) (limit : Nat) : Correct ds xs limit (run fuel ds xs limit) := by
  induction fuel generalizing xs ds tail limit with
  | zero => omega
  | succ n ih =>
    rw [run]
    dsimp only
    split
    · rename_i low
      refine ⟨stop_valid ..,fun ys perm => ?_⟩
      have lower := segment_lower (h.perm (perm.append_right tail))
      rw [perm.length_eq] at lower
      exact Nat.le_trans low lower
    · cases xs with
      | nil =>
        exact ⟨⟨Nat.zero_le _,fun _ => ⟨.rfl,rfl,rfl⟩⟩,fun _ _ => Nat.zero_le _⟩
      | cons v vs =>
        cases vs with
        | nil =>
          have cost : problem.cost ds [v] = (problem.step ds v).1 := by simp [Problem.cost]
          dsimp only
          split
          · rename_i lt
            refine ⟨⟨Nat.le_of_lt lt,fun _ => ⟨.rfl,cost.symm,rfl⟩⟩,?_⟩
            intro ys perm
            rw [List.perm_singleton.mp perm,cost]
            exact Nat.le_refl _
          · rename_i fail
            refine ⟨stop_valid ..,fun ys perm => ?_⟩
            rw [List.perm_singleton.mp perm,cost]
            exact Nat.le_of_not_gt fail
        | cons w ws =>
          let all := v :: w :: ws
          have big : 2 ≤ all.length := by simp [all]
          have small : all.length < n+1 := len
          simp only [halves_eq]
          obtain ⟨good,best⟩ := splits_spec all (all.length / 2) (trial (run n) ds)
              (stop limit ds.length) (fun a => Valid ds all limit a.toPick)
              (fun a ys => a.price ≤ problem.cost ds ys) (stop_valid ..) (by
            intro l r p size a valid
            have sum := p.length_eq
            rw [List.length_append] at sum
            have mid : Live ds (l ++ (r ++ tail)) := by
              rw [← List.append_assoc]
              exact h.perm (p.append_right tail)
            obtain ⟨ok,le,better⟩ := trial_spec (run n) h p (ih (by omega) mid)
              (fun _ after => ih (by omega) after) a valid
            exact ⟨ok,fun _ before => Nat.le_trans le before,better⟩)
          exact ⟨good,fun ys perm => best ys perm (by omega)⟩

theorem optimal (h : Live ds xs) (sorted : xs.Pairwise Before) :
    let a := solve ds xs
    a.order.Perm xs ∧ a.cost = problem.cost ds a.order ∧
      ∀ ys, ys.Perm xs → a.cost ≤ problem.cost ds ys := by
  have full : Live ds (xs ++ []) := by simpa using h
  obtain ⟨⟨le,better⟩,minimal⟩ := run_correct _ (Nat.lt_succ_self _) full (count ds)
  refine ⟨?_,?_,minimal⟩ <;> simp only [solve] <;> split
  · exact (better (by assumption)).1
  · exact .rfl
  · exact (better (by assumption)).2.1
  · exact (Nat.le_antisymm le (Nat.le_of_not_gt (by assumption))).trans
      (baseline h sorted).symm

#print axioms run_correct
#print axioms optimal
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Space
