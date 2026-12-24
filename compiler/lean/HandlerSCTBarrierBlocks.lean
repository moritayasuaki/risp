import HandlerSCTBarrierChain
import HandlerSCTWitnessTree

/-!
The two opposite conjunctions both survive every proper prefix in
the input order. The component therefore forms one block. Its third
root distinguishes the first variable, so symmetry cannot certify it.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Barrier

open Blocks

variable {ds : List BDD} {xs : List Var} {x : Var}

/-- At least two decisions are charged at the first level of every
nonempty order, including orders of a subset of the tests. -/
theorem wide (s : (x::xs).Pairwise Before) (v : Var) (mem : v ∈ x::xs) :
    2 ≤ ((roots x (x::xs)).filter (active v)).length := by
  have on (b : Bool) : active v (chain b (x::xs)) = true :=
    decide_eq_true ((depends_iff (chain_reduced _ s) v).mp ((chain_dep b s v).mpr mem))
  simp only [roots,List.filter_cons,on,if_true,List.length_cons]
  omega

private theorem two (x : Var) (xs : List Var) (ds : List BDD)
    (keep : ∀ b, chain b (x::xs) ∈ ds) : 2 ≤ (Matching.decisions ds).length := by
  have nd : [chain true (x::xs),chain false (x::xs)].Nodup :=
    by simp [distinct (xs := x::xs) (by simp)]
  apply size_le nd
  intro d hd
  rcases List.mem_cons.mp hd with rfl | h
  · exact List.mem_filter.mpr ⟨keep _,by simp [chain_true,Matching.label]⟩
  · obtain rfl := List.mem_singleton.mp h
    exact List.mem_filter.mpr ⟨keep _,by simp [chain_false,Matching.label]⟩

private theorem together (rev : List Var) (h : Live ds (x::xs)) (s : (x::xs).Pairwise Before)
    (keep : ∀ b, chain b (x::xs) ∈ ds) :
    collectBlocks ds rev (x::xs) = [rev.reverse ++ x::xs] := by
  induction xs generalizing ds rev x with
  | nil => simp [collectBlocks]
  | cons y ys ih =>
    have next (b : Bool) : chain b (y::ys) ∈ advance ds x :=
      (mem_advance h.red).mpr ⟨_,keep b,b,(chain_keep b s).symm⟩
    have high := two y ys _ next
    rw [collectBlocks]
    simp only [show decide ((Matching.decisions (advance ds x)).length ≤ 1) = false
      from decide_eq_false (by omega),Bool.false_and,Bool.false_eq_true,if_false]
    rw [ih (x::rev) h.step (List.pairwise_cons.mp s).2 next]
    simp

private theorem nonsymmetric {y : Var} (s : (x::y::xs).Pairwise Before)
    (member : atom x ∈ ds) :
    Symmetry.check ds (x::y::xs) ≠ true := by
  have ne : x ≠ y := by
    have lt := (List.pairwise_cons.mp s).1 y List.mem_cons_self
    rintro rfl
    exact lt.asymm lt
  intro ok
  have test := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp ok (atom x) member) x List.mem_cons_self) y (by simp)
  simp only [ne,beq_iff_eq,Bool.or_eq_true,false_or] at test
  have red : Reduced (atom x) := chain_reduced true (by simp)
  have result (b : Bool) : cofactor x b (atom x) = .leaf b := by
    apply canonical (cofactor_reduced _ _ red) (show Reduced (.leaf b) from trivial)
    intro f
    rw [cofactor_eval _ _ red]
    simp only [atom,chain_true] at red ⊢
    rw [ROBDD.pick red]
    cases b <;> rfl
  rw [result,result] at test
  change BDD.leaf false = BDD.leaf true at test
  contradiction

private theorem no_duplicates (nd : ds.Nodup) : ds.eraseDups = ds := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨absent,once⟩ := List.nodup_cons.mp nd
    have same : (ds.filter fun b => !(b == d)) = ds := by
      apply List.filter_eq_self.mpr
      intro b mem
      have ne : b ≠ d := fun eq => absent (eq ▸ mem)
      simp [ne]
    rw [List.eraseDups_cons,same,ih once]

private theorem project_all (nd : ds.Nodup) (xs ones : List Var) :
    Additive.signed ds xs xs ones = ds := by
  have empty (p : Var → Bool) : (xs.filter fun v => !xs.contains v && p v) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro v mem
    simp [mem]
  have same (b : Bool) : Projection.project ds [] b = ds := by
    change (ds.map id).eraseDups = ds
    rw [List.map_id,no_duplicates nd]
  unfold Additive.signed Additive.mask Additive.zeros
  rw [empty,empty,same,same]

private theorem too_big (n : Nat) (large : 2 ≤ n) : (n+1)^2 < 4^n := by
  have small : n+1 < 2^n := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le large
    induction k with
    | zero => decide
    | succ k ih => rw [← Nat.add_assoc,Nat.pow_succ]; omega
  rw [show 4 = 2^2 from rfl,← Nat.pow_mul,Nat.mul_comm 2 n,Nat.pow_mul]
  exact Nat.pow_lt_pow_left small (by decide)

private theorem zero_bonus (h : Live ds xs) (s : xs.Pairwise Before)
    (big : 2 ≤ xs.length) (asym : Symmetry.check ds xs ≠ true) :
    (measure ds xs xs).bonus = 0 := by
  have zero (ones) : (score ds xs xs ones).bonus = 0 := by
    have large := Nat.not_le_of_gt (too_big xs.length big)
    simp only [score,project_all h.nd,WitnessTree.support_eq h s,if_neg asym,if_neg large]
    split <;> rfl
  suffices ∀ masks a, a.bonus = 0 → (select ds xs xs masks a).bonus = 0 from
    this _ _ (zero [])
  intro masks
  induction masks with
  | nil => exact fun _ e => e
  | cons m ms ih =>
    intro a e
    rw [select]
    split
    · exact ih a e
    · simp only [zero,e,Nat.lt_irrefl,if_false]
      exact ih a e

private theorem sharing_none (h : Live ds xs) (s : xs.Pairwise Before)
    (large : 8 ≤ xs.length) (three : (Matching.decisions ds).length = 3) :
    Sharing.solve ds xs = none := by
  cases e : Sharing.solve ds xs with
  | none => rfl
  | some a =>
    obtain ⟨perm,cost,_⟩ := Sharing.optimal h s e
    have low := (h.perm perm).lower
    rw [perm.length_eq,← cost] at low
    simp only [Sharing.solve] at e
    split at e
    · contradiction
    split at e
    · obtain rfl := Option.some.inj e
      simp only [Sharing.price,three] at low
      omega
    · contradiction

theorem perm_live {es : List BDD} (h : Live ds xs) (p : es.Perm ds) : Live es xs := by
  refine ⟨p.symm.nodup h.nd,fun d hd => h.red d (p.subset hd),h.once,fun v => ?_⟩
  simp only [h.support v,p.mem_iff]

theorem no_shortcut (s : (x::xs).Pairwise Before) (large : 8 ≤ (x::xs).length)
    (p : ds.Perm (roots x (x::xs))) :
    Adaptive.shortcut ds (x::xs) = none := by
  have many : 1 ≤ xs.length := by simp at large; omega
  have h := perm_live (live s many) p
  have m := (count_congr (fun _ => p.mem_iff)).trans (nodes s many)
  have three : (Matching.decisions ds).length = 3 := by
    rw [Matching.decisions,(p.filter _).length_eq]
    simp [roots,atom,chain_true,chain_false,Matching.label]
  have closed : Closed.solve ds (x::xs) = none := by
    rw [Closed.solve,if_pos (.inr (by omega))]
  have matchMiss : Matching.solve ds (x::xs) = none := by
    rw [Matching.solve,if_pos (by omega)]
  have disj : Disjoint.solve ds (x::xs) = none := by
    rw [Disjoint.solve,if_pos (by omega)]
  have one : segments ds (x::xs) = [x::xs] := by
    exact together [] h s (by intro b; apply p.symm.subset; cases b <;> simp [roots])
  have asym : Symmetry.check ds (x::xs) ≠ true := by
    cases xs with
    | nil => contradiction
    | cons y ys => exact nonsymmetric s (p.symm.subset (by simp [roots]))
  have z := zero_bonus h s (by omega) asym
  have block : Blocks.solve ds (x::xs) = none := by
    rw [Blocks.solve,one]
    have lo : bound (x::xs) [measure ds (x::xs) (x::xs)] = (x::xs).length := by
      simp [bound,z]
      omega
    simp only [verify,List.map_cons,List.map_nil,lo,if_neg (by omega : (x::xs).length ≠
      count ds),Nat.lt_irrefl,false_and,if_false]
  simp only [Adaptive.shortcut,closed,matchMiss,sharing_none h s large three,block,disj]

#print axioms wide
#print axioms no_shortcut
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Barrier
