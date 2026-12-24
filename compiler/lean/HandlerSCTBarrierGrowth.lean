import HandlerSCTFallback

/-!
Separate the balanced solver's two-level work lower bound from every
polynomial multiple of the number of subsets, even counting one extra
test outside the large component.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Barrier

/-- Split the exponent into d+1 chunks of j bits. Each of d chunks
pays for a factor of j+1, and the last pays for the fixed coefficient. -/
theorem dominates (c d : Nat) :
    ∃ n₀, ∀ n ≥ n₀, c * (n+1)^d < 2^(n/2) := by
  let k := 2 * (d+1)
  have hk : 0 < k := by unfold k; omega
  refine ⟨c * k^d * k, ?_⟩
  intro n large
  let j := n / k
  have coef : c * k^d < 2^j :=
    Nat.lt_of_le_of_lt ((Nat.le_div_iff_mul_le hk).mpr large) Nat.lt_two_pow_self
  have base : n+1 ≤ k * 2^j :=
    Nat.le_trans (Nat.lt_mul_div_succ n hk) (Nat.mul_le_mul_left k Nat.lt_two_pow_self)
  have exp : j * (d+1) ≤ n/2 := by
    apply (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mpr
    rw [Nat.mul_assoc,Nat.mul_comm (d+1) 2]
    exact Nat.div_mul_le_self n k
  calc
    c * (n+1)^d ≤ c * (k * 2^j)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base d)
    _ = c * k^d * (2^j)^d := by rw [Nat.mul_pow,Nat.mul_assoc]
    _ < 2^j * (2^j)^d := Nat.mul_lt_mul_of_pos_right coef (Nat.pow_pos (Nat.pow_pos (by decide)))
    _ = 2^(j * (d+1)) := by rw [Nat.pow_mul,Nat.pow_succ,Nat.mul_comm]
    _ ≤ 2^(n/2) := Nat.pow_le_pow_right (by decide) exp

/-- The lower bound alone rules out any fixed polynomial overhead
on top of 2^(n+1) for all sufficiently large members of the family. -/
theorem gap (c d : Nat) :
    ∃ n₀, ∀ n ≥ n₀, ∀ w : Nat, 2^(n+n/2) ≤ ((n+1)*(n/2+1))*w →
      c*(n+1)^d * 2^(n+1) < w := by
  obtain ⟨n₀,major⟩ := dominates (2*c) (d+2)
  refine ⟨n₀,?_⟩
  intro n hn w lower
  apply Nat.lt_of_mul_lt_mul_left (a := (n+1)*(n/2+1))
  apply Nat.lt_of_lt_of_le _ lower
  calc
    (n+1)*(n/2+1) * (c*(n+1)^d * 2^(n+1))
        ≤ (n+1)*(n+1) * (c*(n+1)^d * 2^(n+1)) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (by omega))
    _ = 2^n * (2*c * (n+1)^(d+2)) := by
      rw [Nat.pow_succ 2 n,Nat.pow_add (n+1) d 2,Nat.pow_two]
      ac_rfl
    _ < 2^n * 2^(n/2) := Nat.mul_lt_mul_of_pos_left (major n hn) (Nat.pow_pos (by decide))
    _ = 2^(n+n/2) := (Nat.pow_add ..).symm

#print axioms dominates
#print axioms gap

end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Barrier
