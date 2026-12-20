import HandlerInputFacts

/-!
The length of a lexicographic tuple is fixed along equal-level
edges. Ordinary lexicographic order on arbitrarily varying lists
would allow [1] > [0,1] > [0,0,1] > ... .
-/
namespace Risp.HandlerGroup.InputRank

abbrev TupleLT (a b : List Nat) : Prop :=
  a.length = b.length ∧ List.Lex (· < ·) a b

/-- For a fixed length, a smaller head allows a completely arbitrary
tail. With the head unchanged we recurse on the accessible tail. -/
private theorem consAcc (n : Nat) (all : ∀ xs : List Nat, xs.length = n → Acc TupleLT xs)
    (a : Nat) (xs : List Nat) (len : xs.length = n) : Acc TupleLT (a :: xs) := by
  induction a using Nat.strongRecOn generalizing xs with
  | ind a earlier =>
    induction all xs len with
    | intro xs _ ih =>
      refine .intro _ ?_
      intro ys edge
      obtain ⟨size,smaller⟩ := edge
      cases smaller with
      | nil => contradiction
      | rel h =>
        exact earlier _ h _ ((Nat.succ.inj size).trans len)
      | cons h =>
        exact ih _ ⟨Nat.succ.inj size,h⟩ ((Nat.succ.inj size).trans len)

theorem tuple_wf : WellFounded TupleLT := by
  have byLength (n : Nat) : ∀ xs : List Nat, xs.length = n → Acc TupleLT xs := by
    induction n with
    | zero =>
      intro xs len
      simp only [List.length_eq_zero_iff] at len
      subst xs
      exact .intro _ fun _ h => by cases h.2
    | succ n ih =>
      intro xs len
      cases xs with
      | nil => contradiction
      | cons x xs => exact consAcc n ih x xs (Nat.succ.inj len)
  exact ⟨fun xs => byLength xs.length xs rfl⟩

#print axioms tuple_wf
end Risp.HandlerGroup.InputRank
