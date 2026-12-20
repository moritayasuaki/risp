import HandlerRecompress
import HandlerEnumeration
import HandlerStringReduction
import HandlerQuickSat

/-!
Decision of arbitrary finite conjunctions of word equations and
inequations. A checked witness or a proved contradiction may end the
search early. Without either, exhaustive search is fair across choices
of disequality witnesses and stops at the proved small-model bound.
-/
namespace Risp.HandlerGroup.Recompress
open Strings (Test Satisfies)

def Sat (ts : List Test) := ∃ w, Satisfies w ts

private def exhaust (ts : List Test) (n : Nat) :=
  decideTests (fun s => boundedSat s n) ts

private theorem exhaust_sound {ts : List Test} {n : Nat} (h : exhaust ts n = true) :
    Sat ts := by
  obtain ⟨s,mem,hit⟩ := (decideTests_any _ ts).mp h
  obtain ⟨f,model,_⟩ := (boundedSat_iff s n).mp hit
  exact (reduceTests_iff ts).mp ⟨s,mem,f,model⟩

private theorem exhaust_complete {ts : List Test} {n : Nat} (h : Sat ts)
    (large : (limit (testBound ts)).enough n = true) : exhaust ts n = true := by
  obtain ⟨s,mem,sat⟩ := (reduceTests_iff ts).mpr h
  obtain ⟨f,model,short⟩ := uniform (reduceTests_fits mem) sat
  have le := (Big.enough_iff ..).mp large
  exact (decideTests_any _ ts).mpr
    ⟨s,mem,(boundedSat_iff s n).mpr ⟨f,model,fun i => Nat.le_trans (short i) le⟩⟩

/-- The measure is proof-only. The running checker compares to the
symbolic bound using capped arithmetic and starts with empty images. -/
private def search (reject : Nat → Bool) (ts : List Test) (n : Nat) : Bool :=
  if reject n then false
  else if exhaust ts n then true
  else if (limit (testBound ts)).enough n then false
  else search reject ts (n+1)
termination_by (limit (testBound ts)).val - n
decreasing_by
  rename_i short
  rw [Big.enough_iff] at short
  omega

private theorem search_iff (reject : Nat → Bool) (ts : List Test)
    (ok : Sat ts → ∀ n, reject n = false) (n : Nat) :
    search reject ts n = true ↔ Sat ts := by
  fun_induction search reject ts n with
  | case1 n hit =>
    exact ⟨by simp, fun h => by simp [ok h n] at hit⟩
  | case2 n _ hit => exact ⟨fun _ => exhaust_sound hit,fun _ => rfl⟩
  | case3 n _ miss large =>
    exact ⟨by simp,fun h => False.elim (miss (exhaust_complete h large))⟩
  | case4 _ _ _ _ ih => exact ih

def decideWords (reject : Nat → Bool) (ts : List Test) :=
  quickSat ts || search reject ts 0

theorem decideWords_iff (reject : Nat → Bool) (ts : List Test)
    (ok : Sat ts → ∀ n, reject n = false) :
    decideWords reject ts = true ↔ Sat ts := by
  rw [decideWords,Bool.or_eq_true_iff,search_iff reject ts ok]
  exact ⟨fun h => h.elim (fun yes => quickSat_sound yes) id,Or.inr⟩

#print axioms decideWords_iff
end Risp.HandlerGroup.Recompress
