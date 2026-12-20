import HandlerStringWord

/-!
Equality of words requires equality of the number of occurrences of
each character. For example, x ++ x ++ "a" = y ++ y ++ "b" would give
2 * count 'a' x - 2 * count 'a' y = -1. Character counts forget order,
so this is a necessary condition only.
-/
namespace Risp.HandlerGroup.Strings
namespace Balance

private def partLimit := 512

private def variables : Word → List Nat
  | [] => []
  | .text _ :: xs => variables xs
  | .var i :: xs => i :: variables xs

private def weight (w : World) (c : Char) (i : Nat) := (chars w (.var i)).count c

private theorem count_eval (w : World) (c : Char) (a : Word) :
    (eval w a).count c = a.count (.text c) + ((variables a).map (weight w c)).sum := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    rw [eval, List.flatMap_cons, List.count_append, ← eval, ih, List.count_cons]
    cases p with
    | text ch =>
      simp [variables, chars, List.count_cons]
      omega
    | var i =>
      simp [variables, weight]
      omega

private abbrev Terms := List (Nat × Int)

/-- Group repeated occurrences. The coefficient of a variable is its
multiplicity on the left minus its multiplicity on the right. -/
private def coefficients (a b : List Nat) : List Nat → Terms
  | [] => []
  | i :: rest =>
    (i, (a.count i : Int) - b.count i) ::
      coefficients (a.filter (· != i)) (b.filter (· != i)) rest

private def total (f : Nat → Nat) : Terms → Int
  | [] => 0
  | (i,k) :: rest => k * f i + total f rest

private theorem split_sum (f : Nat → Nat) (i : Nat) (a : List Nat) :
    (a.map f).sum = a.count i * f i + ((a.filter (· != i)).map f).sum := by
  induction a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons, List.count_cons, ih]
    by_cases h : x = i
    · simp [h, Nat.add_mul]
      omega
    · simp [h]
      omega

private theorem collect (f : Nat → Nat) (keys a b : List Nat)
    (ha : ∀ i ∈ a, i ∈ keys) (hb : ∀ i ∈ b, i ∈ keys) :
    total f (coefficients a b keys) = ((a.map f).sum : Int) - (b.map f).sum := by
  induction keys generalizing a b with
  | nil =>
    have emptyA := List.eq_nil_iff_forall_not_mem.mpr fun i hi => List.not_mem_nil (ha i hi)
    have emptyB := List.eq_nil_iff_forall_not_mem.mpr fun i hi => List.not_mem_nil (hb i hi)
    simp [emptyA, emptyB, coefficients, total]
  | cons i keys ih =>
    rw [coefficients, total, ih, split_sum f i a, split_sum f i b,
      Int.sub_mul, Int.natCast_add, Int.natCast_add, Int.natCast_mul, Int.natCast_mul]
    · omega
    · intro j hj
      obtain ⟨mem, ne⟩ := List.mem_filter.mp hj
      exact (List.mem_cons.mp (ha j mem)).resolve_left (bne_iff_ne.mp ne)
    · intro j hj
      obtain ⟨mem, ne⟩ := List.mem_filter.mp hj
      exact (List.mem_cons.mp (hb j mem)).resolve_left (bne_iff_ne.mp ne)

private def divisor : Terms → Nat
  | [] => 0
  | (_,k) :: rest => Nat.gcd k.natAbs (divisor rest)

private theorem divisor_total (f : Nat → Nat) (ts : Terms) :
    (divisor ts : Int) ∣ total f ts := by
  induction ts with
  | nil => exact Int.dvd_zero _
  | cons p ts ih =>
    rw [total, divisor]
    apply Int.dvd_add
    · exact Int.dvd_mul_of_dvd_left (Int.dvd_natAbs.mp
        (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left ..)))
    · exact Int.dvd_trans (Int.ofNat_dvd.mpr (Nat.gcd_dvd_right ..)) ih

private def fits (ts : Terms) (d : Int) :=
  decide (divisor ts ∣ d.natAbs) &&
  (!(ts.all (fun p => decide (0 ≤ p.2))) || decide (0 ≤ d)) &&
  (!(ts.all (fun p => decide (p.2 ≤ 0))) || decide (d ≤ 0))

private theorem fits_total (f : Nat → Nat) (ts : Terms) :
    fits ts (total f ts) = true := by
  have dvd := Int.natAbs_dvd_natAbs.mpr (divisor_total f ts)
  rw [Int.natAbs_natCast] at dvd
  simp only [fits, dvd, decide_true, Bool.true_and, Bool.and_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq]
  clear dvd
  induction ts with
  | nil => simp [total]
  | cons p ts ih =>
    simp only [List.all_cons, Bool.and_eq_false_iff, decide_eq_false_iff_not, total]
    constructor
    · by_cases h : 0 ≤ p.2
      · rcases ih.1 with left | right
        · exact .inl (.inr left)
        · exact .inr (Int.add_nonneg (Int.mul_nonneg h (Int.natCast_nonneg _)) right)
      · exact .inl (.inl h)
    · by_cases h : p.2 ≤ 0
      · rcases ih.2 with left | right
        · exact .inl (.inr left)
        · exact .inr (Int.add_nonpos (Int.mul_nonpos_of_nonpos_of_nonneg h (Int.natCast_nonneg _)) right)
      · exact .inl (.inl h)

end Balance

open Balance

/-- Per-character checks for a positive word equation. Work on symbolic
parts only. Skip quadratic checks on large words, without imposing a
length bound on any concrete input. -/
def balanced (a b : Word) : Bool :=
  if a.length + b.length > partLimit then true else
    let x := variables a
    let y := variables b
    let ts := coefficients x y (x ++ y).eraseDups
    (a ++ b).eraseDups.all fun
      | .var _ => true
      | .text c => fits ts ((b.count (.text c) : Int) - a.count (.text c))

theorem balanced_of_eq {w : World} {a b : Word} (h : eval w a = eval w b) :
    balanced a b = true := by
  unfold balanced
  split
  · rfl
  apply List.all_eq_true.mpr
  intro p _
  cases p with
  | var => rfl
  | text c =>
    have counts := count_eval w c a
    rw [h, count_eval] at counts
    have ok := fits_total (weight w c)
      (coefficients (variables a) (variables b) (variables a ++ variables b).eraseDups)
    rw [collect _ _ _ _ (fun i hi => List.mem_eraseDups.mpr (List.mem_append_left _ hi))
      (fun i hi => List.mem_eraseDups.mpr (List.mem_append_right _ hi))] at ok
    have diff : (((variables a).map (weight w c)).sum : Int) -
        ((variables b).map (weight w c)).sum =
        (b.count (.text c) : Int) - a.count (.text c) := by omega
    rw [diff] at ok
    exact ok

namespace Balance

private def literalCount : Word → Nat
  | [] => 0
  | .text _ :: xs => literalCount xs + 1
  | .var _ :: xs => literalCount xs

private def width (w : World) (i : Nat) := (chars w (.var i)).length

private theorem length_eval (w : World) (a : Word) :
    (eval w a).length = literalCount a + ((variables a).map (width w)).sum := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    rw [eval, List.flatMap_cons, List.length_append, ← eval, ih]
    cases p <;> simp [literalCount, variables, chars, width] <;> omega

private theorem total_zero (f : Nat → Nat) (ts : Terms)
    (ok : ts.all (fun t => t.2 == 0) = true) : total f ts = 0 := by
  induction ts with
  | nil => rfl
  | cons p ts ih =>
    simp only [List.all_cons, Bool.and_eq_true, beq_iff_eq] at ok
    simp [total, ok.1, ih ok.2]

private def opposite (i j : Nat) : Terms → Bool
  | (a,k) :: (b,l) :: rest =>
    a == i && b == j && k != 0 && l == -k && rest.all (fun t => t.2 == 0)
  | _ => false

private theorem same_width {i j : Nat} {f : Nat → Nat} {ts : Terms}
    (paired : opposite i j ts = true) (zero : total f ts = 0) : f i = f j := by
  unfold opposite at paired
  split at paired
  · rename_i a k b l rest
    simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at paired
    obtain ⟨⟨⟨⟨rfl,rfl⟩,nz⟩,rfl⟩,trivialRest⟩ := paired
    rw [total, total, total_zero f _ trivialRest, Int.add_zero, Int.neg_mul,
      Int.add_neg_eq_sub, Int.sub_eq_zero] at zero
    exact Int.ofNat_inj.mp (Int.eq_of_mul_eq_mul_left nz zero)
  · contradiction

end Balance

/-- Detect when equality of lengths forces equal widths of the two leading
variables. Group their coefficients first so all other widths must cancel. -/
def aligned (i j : Nat) (xs ys : Word) : Bool :=
  xs.length + ys.length + 2 ≤ partLimit && literalCount xs == literalCount ys &&
    let a := i :: variables xs
    let b := j :: variables ys
    opposite i j (coefficients a b (i :: j :: (a ++ b).eraseDups))

theorem aligned_eq {w : World} {i j : Nat} {xs ys : Word}
    (h : eval w (.var i :: xs) = eval w (.var j :: ys))
    (align : aligned i j xs ys = true) : eval w [.var i] = eval w [.var j] := by
  simp only [aligned, Bool.and_eq_true, beq_iff_eq] at align
  obtain ⟨⟨_,hlit⟩,paired⟩ := align
  have lengths := congrArg List.length h
  rw [length_eval, length_eval, literalCount, literalCount, hlit,
    variables, variables, Nat.add_left_cancel_iff] at lengths
  have eq := same_width (f := width w) paired (by
    rw [collect, lengths, Int.sub_self]
    · intro x hx
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_eraseDups.mpr (List.mem_append_left _ hx)))
    · intro x hx
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_eraseDups.mpr (List.mem_append_right _ hx))))
  simp only [eval, List.flatMap_cons, List.flatMap_nil, List.append_nil] at h ⊢
  exact List.append_inj_left h eq

#print axioms aligned_eq
#print axioms balanced_of_eq
end Risp.HandlerGroup.Strings
