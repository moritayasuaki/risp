import Std

/-!
Small nonnegative solutions of linear constraints on block lengths.

Read each variable in binary, least significant bit first. The discrepancy
between the two sides of each row after shifting right is a signed carry.
Only finitely many carry vectors can occur. Minimizing the total weight at
each step makes the carry vectors along the descent distinct.
-/
namespace Risp.HandlerGroup.Recompress

def linearBound (rows width : Nat) : Nat := 2 ^ ((2 * width + 1) ^ rows + 1)

namespace BinaryCarry

private abbrev Row := List Nat × List Nat
private abbrev Values := Nat → Nat

private def low (f : Values) (i : Nat) := f i % 2
private def high (f : Values) (i : Nat) := f i / 2
private def restore (f g : Values) (i : Nat) := low f i + 2 * g i

private def diff (f : Values) (p : Row) : Int :=
  ((p.1.map f).sum : Int) - (p.2.map f).sum

private def state (cs : List Row) (f : Values) := cs.map (diff f)

private def within (width : Nat) (cs : List Row) (f : Values) : Prop :=
  ∀ p ∈ cs, -(width : Int) ≤ diff f p ∧ diff f p ≤ width

private def weight : List Row → Values → Nat
  | [], _ => 0
  | p :: cs, f => (p.1.map f).sum + (p.2.map f).sum + weight cs f

private theorem restore_sum (f g : Values) (xs : List Nat) :
    (xs.map (restore f g)).sum = (xs.map (low f)).sum + 2 * (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, restore]
    omega

private theorem diff_restore (f g : Values) (p : Row) :
    diff (restore f g) p = diff (low f) p + 2 * diff g p := by
  simp only [diff, restore_sum]
  omega

private theorem decompose (f : Values) : restore f (high f) = f :=
  funext fun i => Nat.mod_add_div (f i) 2

private theorem lift_state {cs : List Row} {f g : Values}
    (eq : state cs g = state cs (high f)) : state cs (restore f g) = state cs f := by
  induction cs with
  | nil => rfl
  | cons p cs ih =>
    simp only [state, List.map_cons, List.cons.injEq] at *
    refine ⟨?_,ih eq.2⟩
    rw [diff_restore, eq.1, ← diff_restore, decompose]

private theorem low_le (f : Values) (xs : List Nat) : (xs.map (low f)).sum ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, low]
    omega

private theorem high_within {width : Nat} {cs : List Row} {f : Values}
    (size : ∀ p ∈ cs, p.1.length ≤ width ∧ p.2.length ≤ width)
    (bound : within width cs f) : within width cs (high f) := by
  intro p hp
  have h := diff_restore f (high f) p
  rw [decompose] at h
  have l := Nat.le_trans (low_le f p.1) (size p hp).1
  have r := Nat.le_trans (low_le f p.2) (size p hp).2
  have d := bound p hp
  unfold diff at *
  omega

private theorem high_weight (cs : List Row) (f : Values) :
    2 * weight cs (high f) ≤ weight cs f := by
  induction cs with
  | nil => simp [weight]
  | cons p cs ih =>
    have a := restore_sum f (high f) p.1
    have b := restore_sum f (high f) p.2
    rw [decompose] at a b
    simp only [weight]
    omega

private theorem zero_weight {cs : List Row} {f : Values} (hz : weight cs f = 0) :
    state cs (fun _ => 0) = state cs f := by
  induction cs with
  | nil => rfl
  | cons p cs ih =>
    simp only [weight, Nat.add_eq_zero_iff] at hz
    have zero : ∀ xs : List Nat, (xs.map (fun _ => 0 : Nat → Nat)).sum = 0 := by
      intro xs
      induction xs <;> simp_all
    rw [state, state, List.map_cons, List.map_cons]
    exact List.cons.injEq .. |>.mpr ⟨by simp [diff, zero, hz], ih hz.2⟩

private def states (width : Nat) : Nat → List (List Int)
  | 0 => [[]]
  | n+1 => (List.range (2 * width + 1)).flatMap fun (i : Nat) =>
      (states width n).map (((i : Int) - width) :: ·)

private theorem state_mem {width : Nat} {cs : List Row} {f : Values}
    (bound : within width cs f) : state cs f ∈ states width cs.length := by
  induction cs with
  | nil => simp [state, states]
  | cons p cs ih =>
    have hp := bound p (by simp)
    rw [List.length_cons, states]
    refine List.mem_flatMap.mpr ⟨(diff f p + width).toNat, List.mem_range.mpr (by omega), ?_⟩
    refine List.mem_map.mpr ⟨state cs f, ih (fun t ht => bound t (by simp [ht])), ?_⟩
    exact congrArg (· :: state cs f) (by omega : ((diff f p + width).toNat : Int) - width = diff f p)

private theorem count_states (width n : Nat) : (states width n).length = (2*width+1)^n := by
  induction n with
  | zero => simp [states]
  | succ n ih =>
    have card (xs : List Nat) :
        (xs.flatMap fun (i : Nat) => (states width n).map (((i : Int) - width) :: ·)).length =
          (states width n).length * xs.length := by
      induction xs with
      | nil => simp
      | cons x xs h =>
        rw [List.flatMap_cons, List.length_append, List.length_map, h, List.length_cons,
          Nat.mul_succ, Nat.add_comm]
    rw [states, card, List.length_range, ih, Nat.pow_succ]

/-- Among assignments realizing a carry vector, take one of least total
weight on the variables that occur. Other indices need no a priori bound. -/
private theorem minimize (cs : List Row) (s : List Int) (f : Values)
    (fixed : f 0 = 0) (eq : state cs f = s) :
    ∃ g : Values, g 0 = 0 ∧ state cs g = s ∧
      ∀ h : Values, h 0 = 0 → state cs h = s → weight cs g ≤ weight cs h := by
  induction bound : weight cs f using Nat.strongRecOn generalizing f with
  | ind n ih =>
    by_cases better : ∃ h : Values, h 0 = 0 ∧ state cs h = s ∧ weight cs h < n
    · obtain ⟨h,h0,hs,hlt⟩ := better
      exact ih _ hlt h h0 hs rfl
    · refine ⟨f, fixed, eq, fun h h0 hs => ?_⟩
      rw [bound]
      exact Nat.le_of_not_gt fun lt => better ⟨h, h0, hs, lt⟩

private theorem within_eq {width : Nat} {cs : List Row} {g f : Values}
    (eq : state cs g = state cs f) (bound : within width cs f) : within width cs g := by
  induction cs with
  | nil => simp [within]
  | cons p cs ih =>
    simp only [state, List.map_cons, List.cons.injEq] at eq
    intro t ht
    rcases List.mem_cons.mp ht with rfl | hy
    · rw [eq.1]
      exact bound t (by simp)
    · exact ih eq.2 (fun q hq => bound q (List.mem_cons_of_mem _ hq)) t hy

/-- Keep enough states for every lighter witness. A least-weight witness
can be shifted right without revisiting its carry vector, so the induction
needs one fewer state. Restoring its low bits adds only one binary digit. -/
private theorem squeeze {width : Nat} {cs : List Row}
    (size : ∀ p ∈ cs, p.1.length ≤ width ∧ p.2.length ≤ width)
    (n : Nat) (available : List (List Int)) (count : available.length ≤ n)
    (f : Values) (fixed : f 0 = 0) (bound : within width cs f)
    (cover : ∀ t : Values, t 0 = 0 → within width cs t → weight cs t ≤ weight cs f →
      state cs t ∈ available) :
    ∃ g : Values, g 0 = 0 ∧ state cs g = state cs f ∧ ∀ i, g i < 2 ^ n := by
  induction n generalizing available f with
  | zero =>
    have mem := cover f fixed bound (Nat.le_refl _)
    have nz := List.length_pos_of_mem mem
    omega
  | succ n ih =>
    obtain ⟨h,h0,hs,minimal⟩ := minimize cs (state cs f) f fixed rfl
    by_cases hz : weight cs h = 0
    · exact ⟨fun _ => 0, rfl, (zero_weight hz).trans hs, fun i => Nat.pow_pos (by decide)⟩
    have less : weight cs (high h) < weight cs h := by
      have := high_weight cs h
      omega
    have fewer : (available.erase (state cs f)).length ≤ n := by
      rw [List.length_erase_of_mem (cover f fixed bound (Nat.le_refl _))]
      omega
    have shrunk : high h 0 = 0 := by simp [high, h0]
    have good := high_within size (within_eq hs bound)
    have smaller := minimal f fixed rfl
    have kept : ∀ t : Values, t 0 = 0 → within width cs t →
        weight cs t ≤ weight cs (high h) → state cs t ∈ available.erase (state cs f) := by
      intro t t0 valid light
      have ne : state cs t ≠ state cs f := by
        intro same
        have := minimal t t0 same
        omega
      exact (List.mem_erase_of_ne ne).mpr (cover t t0 valid (by omega))
    obtain ⟨g,g0,gs,small⟩ := ih _ fewer (high h) shrunk good kept
    refine ⟨restore h g, by simp [restore,low,h0,g0], (lift_state gs).trans hs, ?_⟩
    intro i
    have := small i
    rw [Nat.pow_succ]
    unfold restore low
    omega

end BinaryCarry

open BinaryCarry

/-- A finite system of sums of nonnegative integer variables with variable
zero fixed to one has a bounded solution whenever it has any solution.
Repeated indices express multiplicities. -/
theorem small_linear {cs : List (List Nat × List Nat)} {f : Nat → Nat} {rows width : Nat}
    (fixed : f 0 = 1) (eqs : ∀ p ∈ cs, (p.1.map f).sum = (p.2.map f).sum)
    (nr : cs.length ≤ rows) (nw : ∀ p ∈ cs, p.1.length ≤ width ∧ p.2.length ≤ width) :
    ∃ g : Nat → Nat, g 0 = 1 ∧ (∀ p ∈ cs, (p.1.map g).sum = (p.2.map g).sum) ∧
      ∀ i, g i ≤ linearBound rows width := by
  have bound : within width cs f := by
    intro p hp
    simp [diff, eqs p hp]
  have count : (states width cs.length).length ≤ (2*width+1)^rows := by
    rw [count_states]
    exact Nat.pow_le_pow_right (by omega) nr
  have shifted : high f 0 = 0 := by simp [high, fixed]
  obtain ⟨g,g0,gs,small⟩ := squeeze nw _ _ count (high f) shifted
    (high_within nw bound) (fun _ _ valid _ => state_mem valid)
  refine ⟨restore f g, by simp [restore, low, fixed, g0], ?_, ?_⟩
  · have ok : within 0 cs f := by
      intro p hp
      simp [diff, eqs p hp]
    intro p hp
    have both := within_eq (lift_state gs) ok p hp
    unfold diff at both
    omega
  · intro i
    have := small i
    rw [linearBound, Nat.pow_succ]
    unfold restore low
    omega

#print axioms small_linear
end Risp.HandlerGroup.Recompress
