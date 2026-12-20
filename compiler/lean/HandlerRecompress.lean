import HandlerBlockStep
import HandlerPairStep
import HandlerSmallModel
import HandlerThreshold

/-!
A compression phase first exposes maximal runs, then uncrosses and
compresses a set of disjoint ordered pairs. The variable count cannot
grow. A budget of 20k explicit atoms is invariant under both steps
together, where k bounds the initial size and number of equations.
-/
namespace Risp.HandlerGroup.Recompress

private def factor (k : Nat) := stretch (22*k) * 6

theorem recompress (k : Nat) : Step k (20*k) (factor k) := by
  intro s size d sat
  obtain ⟨a,b,c⟩ := size
  obtain ⟨u,clean,len,vars,m,sol,back⟩ :=
    block_step (n := 22*k) (by omega) sat
  obtain ⟨t,len',vars',m',sol',back'⟩ := pair_step clean sol
  refine ⟨t, ⟨by omega, by omega, by omega⟩, sol', ?_⟩
  intro n st
  obtain ⟨f,h,short⟩ := back _ (back' n st)
  refine ⟨f,h,fun i => Nat.le_trans (short i) ?_⟩
  rw [factor,Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem bound_pow (m c : Nat) : bound m c + 1 ≤ (c+1)^m := by
  induction m with
  | zero => simp [bound]
  | succ m ih =>
    rw [bound,Nat.pow_succ]
    have h := Nat.mul_le_mul_right (c+1) ih
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm _ c] at h
    omega

/-- A symbolic expression for a uniform bound. It is only evaluated
through Big.enough with a cap, never by materializing its value. -/
def limit (k : Nat) : Big :=
  let n := 22*k
  let carry := Big.pow (.num (2*n+1)) (.num (n*n))
  let lengths := Big.pow (.num 2) (.add carry (.num 1))
  let c := Big.mul (.mul (.num (n+1)) lengths) (.num 6)
  let count := Big.pow (.num (2*(20*k)+2)) (.num (20*k+2*k))
  .pow (.add c (.num 1)) count

theorem uniform {s : System} {k : Nat} (size : Fits k k s) (sat : ∃ f, Models f s) :
    Has s (limit k).val := by
  have fit : Fits k (20*k) s := ⟨size.1,size.2.1,by have := size.2.2; omega⟩
  obtain ⟨f,h,short⟩ := small_model (recompress k) fit sat
  refine ⟨f,h,fun i => Nat.le_trans (short i) ?_⟩
  exact Nat.le_trans (Nat.le_succ _) (bound_pow (states k (20*k)) (factor k))

#print axioms recompress
#print axioms uniform
end Risp.HandlerGroup.Recompress
