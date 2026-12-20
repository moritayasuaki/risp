import HandlerCompression
import HandlerPairCompress

/-!
A tag describes one letter repeated a symbolic number of times. Grouping
adjacent tags for the same letter records a sum of length variables.
Positive lengths make these groups exactly the concrete maximal runs.
Expanding a group remains valid even if some summands later become zero.
-/
namespace Risp.HandlerGroup.Recompress

abbrev Tag := Nat × Nat
abbrev Run := Nat × List Nat

def repeatTag (f : Nat → Nat) (p : Tag) := List.replicate (f p.2) p.1

def runCode (f : Nat → Nat) (r : Run) := packPair r.1 (r.2.map f).sum

private def collectTag (p : Tag) : List Run → List Run
  | [] => [(p.1, [p.2])]
  | r :: rs =>
    if p.1 = r.1 then (r.1, p.2 :: r.2) :: rs
    else (p.1, [p.2]) :: r :: rs

def groups : List Tag → List Run
  | [] => []
  | p :: xs => collectTag p (groups xs)

theorem groups_length (xs : List Tag) : (groups xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons p xs ih =>
    rw [groups, List.length_cons]
    cases h : groups xs with
    | nil => simp [collectTag]
    | cons r rs =>
      rw [h, List.length_cons] at ih
      rw [collectTag]
      split <;> simp only [List.length_cons] <;> omega

private theorem group_size {xs : List Tag} {r : Run} (h : r ∈ groups xs) :
    0 < r.2.length ∧ r.2.length ≤ xs.length := by
  induction xs generalizing r with
  | nil => contradiction
  | cons p xs ih =>
    rw [groups] at h
    cases tail : groups xs with
    | nil =>
      rw [tail, collectTag, List.mem_singleton] at h
      simp [h]
    | cons q qs =>
      rw [tail, collectTag] at h
      rw [tail] at ih
      rw [List.length_cons]
      split at h
      · rcases List.mem_cons.mp h with rfl | mem
        · have := ih (List.mem_cons_self (a := q) (l := qs))
          simp only [List.length_cons]
          omega
        · have := ih (List.mem_cons_of_mem _ mem)
          omega
      · rcases List.mem_cons.mp h with rfl | mem
        · simp
        · have := ih mem
          omega

theorem group_width {xs : List Tag} {r : Run} (h : r ∈ groups xs) : r.2.length ≤ xs.length :=
  (group_size h).2

theorem group_nonempty {xs : List Tag} {r : Run} (h : r ∈ groups xs) : r.2 ≠ [] :=
  List.ne_nil_of_length_pos (group_size h).1

theorem groups_expand (g : Nat → Nat) (xs : List Tag) :
    (groups xs).flatMap (fun r => List.replicate ((r.2.map g).sum) r.1) =
      xs.flatMap (repeatTag g) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [groups, List.flatMap_cons, ← ih]
    cases groups xs with
    | nil => simp [collectTag, repeatTag]
    | cons q qs =>
      rw [collectTag]
      split
      · rename_i same
        simp [repeatTag, same, ← List.append_assoc]
      · simp [repeatTag]

private def combine (a n : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(a,n)]
  | p :: rest =>
    if a = p.1 then (a,n + p.2) :: rest else (a,n) :: p :: rest

private def lengths : List Nat → List (Nat × Nat)
  | [] => []
  | a :: xs => combine a 1 (lengths xs)

def blocks (u : List Nat) : List Nat := (lengths u).map fun p => packPair p.1 p.2

private theorem lengths_run (a n : Nat) (ys : List Nat) (pos : 0 < n) :
    lengths (List.replicate n a ++ ys) = combine a n (lengths ys) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, lengths]
    cases n with
    | zero => rfl
    | succ n =>
      rw [ih (Nat.succ_pos _)]
      cases lengths ys with
      | nil => simp [combine, Nat.add_comm]
      | cons b tail =>
        by_cases h : a = b.1
        · simp [combine, h, Nat.add_comm, Nat.add_left_comm]
        · simp [combine, h, Nat.add_comm]

private theorem lengths_group (f : Nat → Nat) (xs : List Tag) (pos : ∀ i, 0 < f i) :
    lengths (xs.flatMap (repeatTag f)) = (groups xs).map (fun r => (r.1,(r.2.map f).sum)) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [List.flatMap_cons, repeatTag, lengths_run _ _ _ (pos _), ih, groups]
    cases groups xs with
    | nil => simp [collectTag, combine]
    | cons q qs =>
      by_cases h : p.1 = q.1 <;> simp [collectTag, combine, h]

theorem blocks_group (f : Nat → Nat) (xs : List Tag) (pos : ∀ i, 0 < f i) :
    blocks (xs.flatMap (repeatTag f)) = (groups xs).map (runCode f) := by
  rw [blocks, lengths_group _ _ pos, List.map_map]
  rfl

private theorem lengths_cons (a : Nat) (x : List Nat) :
    ∃ n t, lengths (a :: x) = (a,n) :: t := by
  rw [lengths]
  cases lengths x with
  | nil => exact ⟨_,_,rfl⟩
  | cons p t =>
    rw [combine]
    split <;> exact ⟨_,_,rfl⟩

theorem blocks_len (u : List Nat) : (blocks u).length ≤ u.length := by
  rw [blocks,List.length_map]
  induction u with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    rw [lengths, List.length_cons]
    cases h : lengths xs with
    | nil => simp [combine]
    | cons p tail =>
      rw [h, List.length_cons] at ih
      rw [combine]
      split <;> simp only [List.length_cons] <;> omega

private theorem lengths_append (x y : List Nat) (h : x.getLast? ≠ y.head?) :
    lengths (x ++ y) = lengths x ++ lengths y := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    simp only [List.cons_append, lengths]
    cases x with
    | nil =>
      cases y with
      | nil => rfl
      | cons b ys =>
        obtain ⟨n,t,eq⟩ := lengths_cons b ys
        simp only [List.nil_append, eq]
        have ne : a ≠ b := by simpa using h
        simp [lengths,combine,ne]
    | cons b xs =>
      rw [ih (by simpa using h)]
      obtain ⟨n,t,eq⟩ := lengths_cons b xs
      rw [eq, List.cons_append, combine, combine]
      split <;> rfl

theorem blocks_append (x y : List Nat) (h : x.getLast? ≠ y.head?) :
    blocks (x ++ y) = blocks x ++ blocks y := by
  simp only [blocks, lengths_append _ _ h, List.map_append]
private def separated : List (Nat × Nat) → Prop
  | [] => True
  | p :: ps => ps.head?.map Prod.fst ≠ some p.1 ∧ separated ps

private theorem lengths_separated (u : List Nat) : separated (lengths u) := by
  induction u with
  | nil => trivial
  | cons a xs ih =>
    rw [lengths]
    cases h : lengths xs with
    | nil => simp [combine, separated]
    | cons p ps =>
      rw [h] at ih
      rw [combine]
      split
      · rename_i same
        simpa only [separated, same] using ih
      · rename_i diff
        exact ⟨by simpa using (Ne.symm diff), ih⟩

private theorem block_neighbors (ps : List (Nat × Nat)) (h : separated ps) :
    ∀ e ∈ edges (ps.map fun p => packPair p.1 p.2), e.1 ≠ e.2 := by
  induction ps with
  | nil => simp [edges]
  | cons p ps ih =>
    rw [separated] at h
    cases ps with
    | nil => simp [edges]
    | cons q qs =>
      intro e mem
      rw [List.map_cons, List.map_cons, edges] at mem
      rcases List.mem_cons.mp mem with rfl | tail
      · intro eq
        have pair := congrArg unpackPair eq
        simp only [double, List.cons.injEq] at pair
        exact h.1 (by simp [pair.1])
      · exact ih h.2 e tail

theorem blocks_diff (u : List Nat) : ∀ e ∈ edges (blocks u), e.1 ≠ e.2 :=
  block_neighbors _ (lengths_separated u)

#print axioms blocks_group
#print axioms groups_expand
#print axioms blocks_diff
#print axioms blocks_append
end Risp.HandlerGroup.Recompress
