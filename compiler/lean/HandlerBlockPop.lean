import HandlerRuns

/-!
Expose the first and last maximal runs of a variable's value. The middle,
if nonempty, has two protected boundaries, so its block compression can
be performed independently of the surrounding letters.
-/
namespace Risp.HandlerGroup.Recompress

structure BlockPop (x : List Nat) where
  lo : List Nat
  mid : List Nat
  hi : List Nat
  parts : lo ++ mid ++ hi = x
  front : lo = List.replicate lo.length (lo.head?.getD 0)
  back : hi = List.replicate hi.length (hi.head?.getD 0)
  shorter : ∀ d, x.length ≤ d+1 → mid.length ≤ d
  clear : mid ≠ [] → ∀ u v, blocks (u ++ (x ++ v)) =
    blocks (u ++ lo) ++ (blocks mid ++ blocks (hi ++ v))

private theorem firstRun (a : Nat) (xs : List Nat) :
    ∃ n ys, List.replicate (n+1) a ++ ys = a :: xs ∧ ys.head? ≠ some a := by
  induction xs with
  | nil => exact ⟨0,[],rfl,by simp⟩
  | cons b xs ih =>
    by_cases same : b = a
    · subst b
      obtain ⟨n,ys,h,ne⟩ := ih
      refine ⟨n+1,ys,?_,ne⟩
      rw [List.replicate_succ, List.cons_append, h]
    · exact ⟨0,b::xs,rfl,by simpa using same⟩

private theorem separated_blocks {a b n m : Nat} {mid : List Nat}
    (front : (mid ++ List.replicate (m+1) b).head? ≠ some a)
    (back : mid.getLast? ≠ some b) (ne : mid ≠ []) (u v : List Nat) :
    let lo := List.replicate (n+1) a
    let hi := List.replicate (m+1) b
    blocks (u ++ ((lo ++ mid ++ hi) ++ v)) =
      blocks (u ++ lo) ++ (blocks mid ++ blocks (hi ++ v)) := by
  let lo := List.replicate (n+1) a
  let hi := List.replicate (m+1) b
  have first : (u ++ lo).getLast? ≠ (mid ++ (hi ++ v)).head? := by
    cases mid with
    | nil => contradiction
    | cons c cs =>
      have diff : a ≠ c := Ne.symm (by simpa using front : c ≠ a)
      simp [lo, List.getLast?_append, List.getLast?_replicate, diff]
  have last : mid.getLast? ≠ (hi ++ v).head? := by
    simpa [hi, List.head?_append, List.head?_replicate] using back
  have joined := blocks_append _ _ first
  rw [blocks_append _ _ last] at joined
  simpa only [List.append_assoc] using joined

theorem block_pop (x : List Nat) : Nonempty (BlockPop x) := by
  cases x with
  | nil => exact ⟨⟨[],[],[],rfl,rfl,rfl,fun _ _ => Nat.zero_le _,fun ne => False.elim (ne rfl)⟩⟩
  | cons a xs =>
    obtain ⟨n,ys,left,front⟩ := firstRun a xs
    cases tail : ys.reverse with
    | nil =>
      have empty := List.reverse_eq_nil_iff.mp tail
      subst ys
      refine ⟨⟨List.replicate (n+1) a, [], [], ?_, by simp [List.head?_replicate], rfl, fun _ _ => Nat.zero_le _,
        fun ne => False.elim (ne rfl)⟩⟩
      simpa using left
    | cons b bs =>
      obtain ⟨m,zs,right,back⟩ := firstRun b bs
      rw [← tail] at right
      replace right := congrArg List.reverse right
      simp only [List.reverse_append, List.reverse_replicate, List.reverse_reverse] at right
      rw [← right] at left front
      rw [← List.append_assoc] at left
      refine ⟨⟨List.replicate (n+1) a, zs.reverse, List.replicate (m+1) b,
        left, by simp [List.head?_replicate], by simp [List.head?_replicate], ?_, ?_⟩⟩
      · intro d h
        rw [← left] at h
        simp only [List.length_append, List.length_replicate] at h
        omega
      · rw [← left]
        exact separated_blocks front (by simpa using back)

#print axioms block_pop
end Risp.HandlerGroup.Recompress
