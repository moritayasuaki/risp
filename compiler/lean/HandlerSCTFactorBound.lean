import HandlerSCTFactor
import HandlerSCTFour

/-!
Bounding each component by 4^b and multiplying by the number of
components would add an unnecessary factor of n. Instead charge each
of the k tests in a component a share of 4^k, using that 4^k/k is
increasing for k ≥ 1. All inequalities below are on the executable
work counter, not timings.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Independent

variable {ds as bs : List BDD} {xs : List Var} {a b : Result} {k l m n : Nat}

private theorem scale (pos : 0 < k) (le : k ≤ m) :
    4^k * m ≤ k * 4^m := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
  clear le
  induction d with
  | zero => exact Nat.le_of_eq (Nat.mul_comm _ _)
  | succ d ih =>
    have grow : k+d+1 ≤ (k+d) * 4 := by omega
    apply Nat.le_trans (Nat.mul_le_mul_left _ grow)
    rw [← Nat.mul_assoc,← Nat.add_assoc,Nat.pow_succ,← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ ih

private theorem combine (pos : 0 < k) (pos' : 0 < l) :
    4^k + 4^l ≤ 4^(k+l) := by
  rw [Nat.pow_add]
  have a := Nat.pow_le_pow_right (by decide : 0 < 4) pos
  have b := Nat.pow_le_pow_right (by decide : 0 < 4) pos'
  change 4 ≤ 4^k at a
  change 4 ≤ 4^l at b
  have := Nat.mul_le_mul_left (4^k) b
  have := Nat.mul_le_mul_right (4^l) a
  omega

structure Bounds (a : Result) (n width : Nat) : Prop where
  largest : a.largest ≤ n
  four : a.work ≤ 4^n
  weighted : ∀ m, a.largest ≤ m → 0 < n → 2 * a.work * m ≤ n * 4^m
  peak : a.peak ≤ (n+2) * (3 * width)

theorem single_bound (child : Bool) (ds : List BDD) (xs : List Var) :
    Bounds (single child ds xs) xs.length (ds.length + count ds) := by
  simp only [single]
  split
  · exact ⟨Nat.le_refl _,Nat.zero_le _,fun _ _ _ => by simp,Nat.zero_le _⟩
  · exact ⟨Nat.le_refl _,Space.solve_four ds xs,fun m le pos =>
    Nat.le_trans (Nat.mul_le_mul_right m (Space.solve_four_nonempty ds xs pos)) (scale pos le),Space.solve_peak ..⟩

private theorem Bounds.mono {w W : Nat} (h : Bounds a k w) (le : w ≤ W) :
    Bounds a k W :=
  { h with peak := Nat.le_trans h.peak (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ le)) }

private theorem Bounds.join_bound {w : Nat} (left : Bounds a k w) (right : Bounds b l w)
    (pos : 0 < k) (pos' : 0 < l) (eq : k + l = n) : Bounds (join a b) n w := by
  subst n
  refine ⟨Nat.max_le.mpr ⟨Nat.le_trans left.largest (by omega),
    Nat.le_trans right.largest (by omega)⟩,
    Nat.le_trans (Nat.add_le_add left.four right.four) (combine pos pos'),?_,?_⟩
  · intro m le _
    obtain ⟨ha,hb⟩ := Nat.max_le.mp le
    change 2 * (a.work + b.work) * m ≤ _
    rw [Nat.mul_add,Nat.add_mul,Nat.add_mul]
    exact Nat.add_le_add (left.weighted m ha pos) (right.weighted m hb pos')
  · exact Nat.max_le.mpr ⟨Nat.le_trans left.peak (Nat.mul_le_mul_right _ (by omega)),
      Nat.le_trans right.peak (Nat.mul_le_mul_right _ (by omega))⟩

private theorem width_mono (nd : as.Nodup) (sub : as ⊆ ds) :
    as.length + count as ≤ ds.length + count ds :=
  Nat.add_le_add (size_le nd sub) (count_mono sub)

theorem run_bound (child : Bool) (fuel : Nat) (h : Live ds xs) :
    Bounds (run child fuel ds xs) xs.length (ds.length + count ds) := by
  induction fuel generalizing ds xs child with
  | zero => exact single_bound ..
  | succ fuel ih =>
    rw [run]
    split
    · exact single_bound ..
    · rename_i nonempty
      have s := partition_ok h
      have l := (single_bound true _ (xs.filter (partition ds xs).pick)).mono (width_mono s.ndA
        (fun d hd => (s.cover d).mpr (.inl hd)))
      have r := (ih true (s.live h).2).mono (width_mono s.ndB
        (fun d hd => (s.cover d).mpr (.inr hd)))
      have len := (List.filter_append_perm (partition ds xs).pick xs).length_eq
      rw [List.length_append] at len
      exact l.join_bound r (by omega) (by omega) len

theorem bounds (h : Live ds xs) :
    Bounds (solve ds xs) xs.length (ds.length + count ds) :=
  run_bound false xs.length h

/-- Pad the number of tests up to N, enough for two copies of the
largest component. Odd N leaves one additional factor of two. -/
theorem Bounds.padded {w N : Nat} (h : Bounds a n w) (pad : n ≤ N)
    (small : 2 * a.largest ≤ N) : a.work ≤ 2^N := by
  by_cases pos : 0 < n
  · by_cases big : 2 ≤ N
    · let m := N/2
      have mp : 0 < m := by unfold m; omega
      have work := h.weighted m (by unfold m; omega) pos
      apply Nat.le_of_mul_le_mul_right _ (show 0 < 2*m by omega)
      rw [← Nat.mul_assoc,Nat.mul_comm a.work 2]
      apply Nat.le_trans work
      have power : 2^(2*m) = 4^m := Nat.pow_mul ..
      rcases (show N = 2*m ∨ N = 2*m+1 by unfold m; omega) with even | odd
      · rw [even,power,Nat.mul_comm (4^m)]
        exact Nat.mul_le_mul_right _ (by omega)
      · rw [odd,Nat.pow_succ,power,Nat.mul_assoc,Nat.mul_comm (4^m)]
        exact Nat.mul_le_mul_right _ (by omega)
    · have work := h.weighted 1 (by omega) pos
      rw [show N = 1 by omega]
      rw [show n = 1 by omega] at work
      omega
  · have f := h.four
    rw [show n = 0 by omega,Nat.pow_zero] at f
    exact Nat.le_trans f (Nat.pow_pos (by decide))

theorem Bounds.two {w : Nat} (h : Bounds a n w) (small : a.largest ≤ n/2) :
    a.work ≤ 2^n :=
  h.padded (Nat.le_refl _) (by omega)

/-- Every extra test above half costs at most a factor of four. -/
theorem Bounds.slack {w d : Nat} (h : Bounds a n w) (small : a.largest ≤ n/2 + d) :
    a.work ≤ 4^d * 2^n := by
  have work := h.padded (N := 2*d+n) (by omega) (by omega)
  rw [Nat.pow_add,Nat.pow_mul] at work
  exact work

/-- An input-side criterion independent of the algorithm. Every live
test lies in a set of at most m tests closed under sharing a root. -/
def Grouped (ds : List BDD) (xs : List Var) (m : Nat) : Prop :=
  ∀ x ∈ xs, ∃ ys : List Var, x ∈ ys ∧ ys.length ≤ m ∧
    ∀ d ∈ ds, ∀ u v, Depends d u → Depends d v → u ∈ ys → v ∈ ys

private theorem first_group {x : Var} (h : Live ds (x :: xs))
    (groups : Grouped ds (x :: xs) m) :
    let p := (partition ds (x :: xs)).pick
    0 < ((x :: xs).filter p).length ∧ ((x :: xs).filter p).length ≤ m := by
  obtain ⟨ys,hx,len,closed⟩ := groups x List.mem_cons_self
  obtain ⟨seed,least⟩ := partition_component h
  constructor
  · simp only [List.filter_cons,seed,↓reduceIte,List.length_cons,Nat.succ_pos]
  · apply Nat.le_trans (size_le (h.once.filter _) _) len
    exact fun v hv => least (· ∈ ys) hx closed v (List.mem_filter.mp hv).2

theorem Grouped.largest (groups : Grouped ds xs m) (h : Live ds xs) :
    (solve ds xs).largest ≤ m := by
  suffices ∀ fuel child, xs.length ≤ fuel → (run child fuel ds xs).largest ≤ m from
    this _ false (Nat.le_refl xs.length)
  intro fuel child
  induction fuel generalizing ds xs child with
  | zero =>
    intro len
    change xs.length ≤ m
    omega
  | succ fuel ih =>
    intro len
    cases xs with
    | nil => exact Nat.zero_le m
    | cons x xs =>
      let b := partition ds (x :: xs)
      have sum := (List.filter_append_perm b.pick (x :: xs)).length_eq
      rw [List.length_append] at sum
      obtain ⟨pos,small⟩ := first_group h groups
      rw [run]
      split
      · change (x :: xs).length ≤ m
        unfold b at sum
        omega
      · have s := partition_ok h
        refine Nat.max_le.mpr ⟨small,ih ?_ (s.live h).2 true ?_⟩
        · intro v hv
          obtain ⟨ys,mem,size,closed⟩ := groups v (List.mem_filter.mp hv).1
          exact ⟨ys,mem,size,fun d hd => closed d ((s.cover d).mpr (.inr hd))⟩
        · unfold b at sum
          omega

theorem solve_two (h : Live ds xs) (groups : Grouped ds xs (xs.length/2)) :
    (solve ds xs).work ≤ 2^xs.length :=
  (bounds h).two (groups.largest h)

/-- Charge every support index and expansion mask along the entire
sequence of component searches, even if earlier ones are not reclaimed. -/
def preprocess : Nat → List BDD → List Var → Nat
  | 0, _, _ => 0
  | fuel+1, ds, xs =>
    let part := partition ds xs
    let l := xs.filter part.pick
    let r := xs.filter (fun v => !part.pick v)
    partitionEntries ds xs +
      if l.length = 0 ∨ r.length = 0 then 0 else preprocess fuel part.right r

def passBound (r n : Nat) := r*n + n*(r*n+n) + n

theorem preprocess_bound (fuel : Nat) (h : Live ds xs) :
    preprocess fuel ds xs ≤ fuel * passBound ds.length xs.length := by
  induction fuel generalizing ds xs with
  | zero => simp [preprocess]
  | succ fuel ih =>
    rw [preprocess,Nat.succ_mul,Nat.add_comm (fuel * _)]
    apply Nat.add_le_add (partition_space h)
    split
    · exact Nat.zero_le _
    · have s := partition_ok h
      apply Nat.le_trans (ih (s.live h).2)
      have roots := size_le s.ndB (ys := ds) (fun d hd => (s.cover d).mpr (.inr hd))
      have len := List.length_filter_le (fun v => !(partition ds xs).pick v) xs
      have rn := Nat.mul_le_mul roots len
      exact Nat.mul_le_mul_left _ (Nat.add_le_add
        (Nat.add_le_add rn (Nat.mul_le_mul len (Nat.add_le_add rn len))) len)

/-- A frame inside any component is bounded by the original forest,
including residuals constructed for the next candidate test. -/
theorem component_frame {ys vars : List Var} {fuel cap : Nat}
    (sub : as ⊆ ds) (ok : Live as vars) (f : Space.Frame as vars fuel bs ys cap) :
    bs.length + cap ≤ ds.length + count ds ∧
    count bs ≤ (ds.length + count ds) * count ds ∧
    ∀ v, count (problem.step bs v).2 ≤ 2 * (ds.length + count ds) * count ds := by
  obtain ⟨_,width,dag,step⟩ := Space.frame_space ok f
  have le := width_mono ok.nd sub
  exact ⟨Nat.le_trans width le,Nat.le_trans dag (Nat.mul_le_mul le (count_mono sub)),
    fun v => Nat.le_trans (step v) (Nat.mul_le_mul (Nat.mul_le_mul_left _ le) (count_mono sub))⟩

#print axioms preprocess_bound
#print axioms component_frame
#print axioms Grouped.largest
#print axioms solve_two
#print axioms bounds
#print axioms Bounds.padded
#print axioms Bounds.two
#print axioms Bounds.slack
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Independent
