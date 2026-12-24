import HandlerSCTBarrierGrowth

/-!
A lower bound of 4^n divided by a factor exponential in (log n)^2
on the subsequence n = 2^k excludes every fixed rational base less
than four, even with polynomial overhead and an extra isolated test.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Barrier

private theorem bernoulli (a m : Nat) : (a + 1 + m) * a^m ≤ (a+1)^(m+1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have step : (a+1+(m+1)) * a ≤ (a+1+m) * (a+1) := by
      rw [← Nat.add_assoc, Nat.succ_mul, Nat.mul_succ]
      omega
    calc
      (a+1+(m+1)) * a^(m+1) = ((a+1+(m+1)) * a) * a^m := by
        rw [Nat.pow_succ]
        ac_rfl
      _ ≤ ((a+1+m) * (a+1)) * a^m := Nat.mul_le_mul_right _ step
      _ = ((a+1+m) * a^m) * (a+1) := by ac_rfl
      _ ≤ (a+1)^(m+1) * (a+1) := Nat.mul_le_mul_right _ ih
      _ = (a+1)^(m+1+1) := (Nat.pow_succ ..).symm

/-- Each group of a+1 factors pays for at least one extra bit. -/
private theorem amplify {a r j n : Nat} (gap : a < r) (enough : (a+1)*j ≤ n) :
    2^j * a^n ≤ r^n := by
  have group : 2 * a^(a+1) ≤ r^(a+1) := by
    refine Nat.le_trans ?_ (Nat.le_trans (bernoulli a a) (Nat.pow_le_pow_left gap _))
    rw [Nat.pow_succ, Nat.mul_comm (a^a), ← Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (by omega)
  have chunks : 2^j * a^((a+1)*j) ≤ r^((a+1)*j) := by
    rw [Nat.pow_mul, Nat.pow_mul, ← Nat.mul_pow]
    exact Nat.pow_le_pow_left group _
  rw [← Nat.add_sub_of_le enough, Nat.pow_add, Nat.pow_add r, ← Nat.mul_assoc]
  exact Nat.mul_le_mul chunks (Nat.pow_le_pow_left (Nat.le_of_lt gap) _)

private theorem budget (p d k : Nat) :
    p + (k+1)*d + (k+2)^2 ≤ (p+d+4)*(k+1)^2 := by
  have one : k+1 ≤ (k+1)^2 := by
    rw [Nat.pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  have square : (k+2)^2 ≤ 4*(k+1)^2 := by
    have h := Nat.pow_le_pow_left (show k+2 ≤ 2*(k+1) by omega) 2
    rw [Nat.mul_pow] at h
    exact h
  rw [Nat.add_mul (p+d) 4, Nat.add_mul p d, Nat.mul_comm (k+1) d]
  exact Nat.add_le_add (Nat.add_le_add (Nat.le_mul_of_pos_right _ (by omega))
    (Nat.mul_le_mul_left _ one)) square

/-- The denominator b is cleared explicitly. The comparison counts
one more variable for the isolated component than the balanced call. -/
theorem gap_four (a b c d : Nat) (bpos : 0 < b) (ratio : a < 4*b) :
    ∃ k₀, ∀ k ≥ k₀, ∀ w : Nat, 4^(2^k) ≤ 2^((k+2)^2)*w →
      c*(2^k+1)^d * a^(2^k+1) < b^(2^k+1) * w := by
  obtain ⟨k₀,major⟩ := dominates ((a+1)*(c*a+d+4)) 2
  refine ⟨k₀,?_⟩
  intro k large w lower
  let n := 2^k
  let loss := (k+2)^2
  let j := c*a + (k+1)*d + loss
  have enough : (a+1)*j ≤ n := by
    refine Nat.le_trans (Nat.mul_le_mul_left (a+1) (budget (c*a) d k)) ?_
    rw [← Nat.mul_assoc]
    exact Nat.le_trans (Nat.le_of_lt (major k large))
      (Nat.pow_le_pow_right (by decide) (Nat.div_le_self k 2))
  have positive : 0 < n := Nat.pow_pos (by decide)
  by_cases zero : a = 0
  · have pw : 0 < w := by
      apply Nat.pos_of_ne_zero
      intro eq
      have ne := Nat.pow_pos (n := 2^k) (by decide : 0 < 4)
      rw [eq,Nat.mul_zero] at lower
      omega
    simp only [zero,Nat.zero_pow (Nat.succ_pos _),Nat.mul_zero]
    exact Nat.mul_pos (Nat.pow_pos bpos) pw
  have power : (n+1)^d ≤ 2^((k+1)*d) := by
    rw [Nat.pow_mul]
    apply Nat.pow_le_pow_left
    rw [Nat.pow_succ]
    unfold n at positive ⊢
    omega
  have overhead : (c*a) * (n+1)^d * 2^loss < 2^j := by
    unfold j
    rw [Nat.pow_add, Nat.pow_add]
    apply Nat.mul_lt_mul_of_pos_right _ (Nat.pow_pos (by decide))
    apply Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self
      (Nat.pow_pos (Nat.succ_pos n)))
    exact Nat.mul_le_mul_left _ power
  apply Nat.lt_of_mul_lt_mul_left (a := 2^loss)
  calc
    2^loss * (c*(n+1)^d * a^(n+1)) = (c*a * (n+1)^d * 2^loss) * a^n := by
      rw [Nat.pow_succ a]
      ac_rfl
    _ < 2^j * a^n := Nat.mul_lt_mul_of_pos_right overhead (Nat.pow_pos (by omega))
    _ ≤ (4*b)^n := amplify ratio enough
    _ = 4^n*b^n := Nat.mul_pow ..
    _ ≤ (2^loss*w)*b^(n+1) := Nat.mul_le_mul lower
      (Nat.pow_le_pow_right bpos (Nat.le_succ _))
    _ = 2^loss * (b^(n+1)*w) := by ac_rfl

#print axioms gap_four
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Barrier
