import Std

/-!
The small-model bound is much larger than any feasible search depth.
Keep it symbolic. To compare it to n, all subexpressions can be capped
at n+1, including exponents and bases. In particular a cap is always
positive and therefore preserves the distinction between zero and one.
-/
namespace Risp.HandlerGroup.Recompress

inductive Big where
  | num (k : Nat)
  | add (a b : Big)
  | mul (a b : Big)
  | pow (a b : Big)

namespace Big

/-- Unrestricted semantics, only needed to state and prove the bound. -/
def val : Big → Nat
  | .num k => k
  | .add a b => a.val + b.val
  | .mul a b => a.val * b.val
  | .pow a b => a.val ^ b.val

private theorem cap_mul_left (c a b : Nat) :
    min c (min c a * b) = min c (a * b) := by
  by_cases le : a ≤ c
  · rw [Nat.min_eq_right le]
  · cases b with
    | zero => simp
    | succ b =>
      have ca := Nat.le_of_not_ge le
      have h := Nat.le_mul_of_pos_right c (Nat.succ_pos b)
      have h' := Nat.le_trans ca (Nat.le_mul_of_pos_right a (Nat.succ_pos b))
      rw [Nat.min_eq_left ca, Nat.min_eq_left h, Nat.min_eq_left h']

private theorem cap_mul (c a b : Nat) :
    min c (min c a * min c b) = min c (a * b) := by
  rw [cap_mul_left, Nat.mul_comm, cap_mul_left, Nat.mul_comm]

private theorem cap_base (c a e : Nat) :
    min c (min c a ^ e) = min c (a ^ e) := by
  by_cases le : a ≤ c
  · rw [Nat.min_eq_right le]
  · by_cases zero : e = 0
    · simp [zero]
    have ca := Nat.le_of_not_ge le
    have h := Nat.le_trans ca (Nat.le_self_pow zero a)
    rw [Nat.min_eq_left ca, Nat.min_eq_left (Nat.le_self_pow zero c), Nat.min_eq_left h]

private theorem cap_power (n a e : Nat) :
    min (n+1) (min (n+1) a ^ min (n+1) e) = min (n+1) (a ^ e) := by
  rw [cap_base]
  by_cases le : e ≤ n+1
  · rw [Nat.min_eq_right le]
  have cap := Nat.le_of_not_ge le
  rw [Nat.min_eq_left cap]
  by_cases zero : a = 0
  · subst a
    rw [Nat.zero_pow (Nat.succ_pos _), Nat.zero_pow (by omega : 0 < e)]
  by_cases one : a = 1
  · simp [one]
  have two : 2 ≤ a := by omega
  have high : n+1 ≤ a^(n+1) :=
    Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self) (Nat.pow_le_pow_left two _)
  have full := Nat.le_trans high (Nat.pow_le_pow_right (by omega : 0 < a) cap)
  rw [Nat.min_eq_left high, Nat.min_eq_left full]

/-- Tail recursion stops when the accumulator reaches the cap. For bases
of at least two the accumulator doubles or better at every step. -/
private def power (c a : Nat) : Nat → Nat → Nat
  | 0, acc => min c acc
  | e+1, acc =>
    if a = 0 then 0
    else if a = 1 then min c acc
    else if c ≤ acc then c
    else power c a e (a * acc)

private theorem power_eq (c a e acc : Nat) : power c a e acc = min c (a^e * acc) := by
  induction e generalizing acc with
  | zero => simp [power]
  | succ e ih =>
    rw [power]
    split
    · rename_i zero
      simp [zero]
    split
    · rename_i one
      simp [one]
    split
    · rename_i large
      exact (Nat.min_eq_left (Nat.le_trans large
        (Nat.le_mul_of_pos_left acc (Nat.pow_pos (by omega : 0 < a))))).symm
    · rw [ih, Nat.pow_succ, Nat.mul_assoc]

private def cut (n : Nat) : Big → Nat
  | .num k => min (n+1) k
  | .add a b => min (n+1) (cut n a + cut n b)
  | .mul a b => min (n+1) (cut n a * cut n b)
  | .pow a b => power (n+1) (cut n a) (cut n b) 1

private theorem cut_eq (n : Nat) (x : Big) : cut n x = min (n+1) x.val := by
  induction x with
  | num => rfl
  | add a b ha hb =>
    rw [cut, val, ha, hb]
    omega
  | mul a b ha hb => rw [cut, val, ha, hb, cap_mul]
  | pow a b ha hb => rw [cut, val, ha, hb, power_eq, Nat.mul_one, cap_power]

def enough (x : Big) (n : Nat) : Bool := decide (cut n x ≤ n)

theorem enough_iff (x : Big) (n : Nat) : x.enough n = true ↔ x.val ≤ n := by
  rw [enough, decide_eq_true_eq, cut_eq]
  omega

#print axioms enough_iff
end Big
end Risp.HandlerGroup.Recompress
