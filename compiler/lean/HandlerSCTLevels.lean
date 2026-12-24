import HandlerSCTPartition

/-!
Stream sublists in order of increasing length. Each level reads the
same input and threads the previous level's accumulator through the
visitor. No collection of sublists is retained by the iterator.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Sparse

variable {α : Type}

private def firstLevels (xs : List Var) (visit : List Var → α → α) (init : α) : Nat → α
  | 0 => init
  | k+1 => Space.stream xs k (xs.length-k) (fun ys _ => visit ys)
      (firstLevels xs visit init k)

def levels (xs : List Var) (visit : List Var → α → α) (init : α) : α :=
  firstLevels xs visit init (xs.length+1)

/-- The caller checks the accumulator before starting a level. Within
the level, check again before entering each remaining sibling subtree.
Only the selected tests are needed by the visitor. -/
private def streamUntil (xs : List Var) (k r : Nat)
    (visit : List Var → α → α) (init : α) (halt : α → Bool) : α :=
  match k, r, xs with
  | 0, _, _ => visit [] init
  | _+1, 0, _ => visit xs init
  | _+1, _+1, [] => init
  | k+1, r+1, x :: xs =>
    let first := streamUntil xs k (r+1) (fun ys => visit (x :: ys)) init halt
    if halt first then first else streamUntil xs (k+1) r visit first halt

private def moreLevels (xs : List Var) (visit : List Var → α → α) (halt : α → Bool) :
    Nat → Nat → α → α
  | 0, _, a => a
  | remaining+1, k, a =>
    if halt a then a else
      moreLevels xs visit halt remaining (k+1) (streamUntil xs k remaining visit a halt)

/-- Stop before the next subset as soon as the accumulator requests it. -/
def levelsUntil (xs : List Var) (visit : List Var → α → α) (init : α) (halt : α → Bool) : α :=
  moreLevels xs visit halt (xs.length+1) 0 init

private theorem stream_stopped (xs : List Var) (k r : Nat)
    (visit : List Var → α → α) (init : α) (fixed : ∀ ys, visit ys init = init) :
    Space.stream xs k r (fun ys _ => visit ys) init = init := by
  induction xs generalizing k r visit with
  | nil => cases k <;> cases r <;> simp [Space.stream,fixed]
  | cons x xs ih =>
    cases k with
    | zero => exact fixed _
    | succ k =>
      cases r with
      | zero => exact fixed _
      | succ r =>
        rw [Space.stream,ih k (r+1) (fun ys => visit (x :: ys)) (fun ys => fixed _)]
        exact ih _ _ visit fixed

private theorem streamUntil_eq (xs : List Var) (k r : Nat)
    (visit : List Var → α → α) (init : α) (halt : α → Bool)
    (stops : ∀ ys a, halt a = true → visit ys a = a) :
    streamUntil xs k r visit init halt = Space.stream xs k r (fun ys _ => visit ys) init := by
  induction xs generalizing k r visit init with
  | nil => cases k <;> cases r <;> rfl
  | cons x xs ih =>
    cases k with
    | zero => rfl
    | succ k =>
      cases r with
      | zero => rfl
      | succ r =>
        rw [streamUntil,Space.stream,ih k (r+1) (fun ys => visit (x :: ys)) init
          (fun ys => stops _)]
        split
        · rename_i done
          exact (stream_stopped _ _ _ visit _ (fun ys => stops ys _ done)).symm
        · exact ih _ _ visit _ stops

private theorem levels_stopped (xs : List Var) (visit : List Var → α → α)
    (init : α) (k n : Nat) (fixed : ∀ ys,
      visit ys (firstLevels xs visit init k) = firstLevels xs visit init k) :
    firstLevels xs visit init (k+n) = firstLevels xs visit init k := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← Nat.add_assoc,firstLevels,ih]
    exact stream_stopped _ _ _ visit _ fixed

theorem levelsUntil_eq (xs : List Var) (visit : List Var → α → α) (init : α)
    (halt : α → Bool) (stops : ∀ ys a, halt a = true → visit ys a = a) :
    levelsUntil xs visit init halt = levels xs visit init := by
  suffices loop : ∀ n k, k+n = xs.length+1 →
      moreLevels xs visit halt n k (firstLevels xs visit init k) = levels xs visit init from
    loop _ 0 (Nat.zero_add _)
  intro n
  induction n with
  | zero =>
    intro k size
    rw [Nat.add_zero] at size
    rw [size,moreLevels,levels]
  | succ n ih =>
    intro k size
    rw [moreLevels]
    split
    · rename_i done
      rw [levels,← size]
      exact (levels_stopped xs visit init k _ (fun ys => stops ys _ done)).symm
    · rw [streamUntil_eq _ _ _ _ _ _ stops]
      have tail := ih (k+1) (by omega)
      rw [firstLevels,show xs.length-k = n by omega] at tail
      exact tail

/-- Record the exact sublist, including its order. A permutation of
the same tests would not in general be the same lookup key. -/
private theorem level_spec (xs : List Var) (k : Nat) (visit : List Var → α → α)
    (init : α) (P : α → Prop) (Q : List Var → α → Prop) (key : List Var → List Var)
    (start : P init)
    (step : ∀ ys, ys.Sublist xs → ys.length = k → ∀ a, P a →
      P (visit ys a) ∧ Q (key ys) (visit ys a) ∧ ∀ zs, Q zs a → Q zs (visit ys a)) :
    let out := Space.splits xs k (fun ys _ => visit ys) init
    P out ∧ (∀ zs, Q zs init → Q zs out) ∧
      ∀ ys, ys.Sublist xs → ys.length = k → Q (key ys) out := by
  induction xs generalizing k visit key init with
  | nil =>
    cases k with
    | zero =>
      obtain ⟨ok,hit,keep⟩ := step [] .slnil rfl init start
      exact ⟨ok,keep,fun ys sub _ => by rw [List.sublist_nil.mp sub]; exact hit⟩
    | succ k =>
      refine ⟨start,fun _ h => h,?_⟩
      intro ys sub len
      simp [List.sublist_nil.mp sub] at len
  | cons x xs ih =>
    cases k with
    | zero =>
      obtain ⟨ok,hit,keep⟩ := step [] (List.nil_sublist _) rfl init start
      exact ⟨ok,keep,fun ys _ len => List.length_eq_zero_iff.mp len ▸ hit⟩
    | succ k =>
      obtain ⟨left,keepL,hitL⟩ := ih k (fun ys => visit (x :: ys)) init
        (fun ys => key (x :: ys)) start (fun ys sub len =>
          step (x :: ys) (sub.cons_cons x) (congrArg Nat.succ len))
      obtain ⟨right,keepR,hitR⟩ := ih (k+1) visit _ key left (fun ys sub =>
        step ys (sub.cons x))
      refine ⟨right,fun zs h => keepR zs (keepL zs h),?_⟩
      intro ys sub len
      rcases List.sublist_cons_iff.mp sub with tail | ⟨zs,rfl,tail⟩
      · exact hitR ys tail len
      · exact keepR _ (hitL zs tail (Nat.succ.inj len))

theorem levels_spec (xs : List Var) (visit : List Var → α → α) (init : α)
    (P : Nat → α → Prop) (Q : List Var → α → Prop) (start : P 0 init)
    (step : ∀ k ys, ys.Sublist xs → ys.length = k → ∀ a, P k a →
      P k (visit ys a) ∧ Q ys (visit ys a) ∧ ∀ zs, Q zs a → Q zs (visit ys a))
    (next : ∀ k, k ≤ xs.length → ∀ a, P k a →
      (∀ ys, ys.Sublist xs → ys.length = k → Q ys a) → P (k+1) a) :
    P (xs.length+1) (levels xs visit init) := by
  suffices all : ∀ n, n ≤ xs.length+1 → P n (firstLevels xs visit init n) from
    all _ (Nat.le_refl _)
  intro n le
  induction n with
  | zero => exact start
  | succ k ih =>
    have ok := Nat.le_of_succ_le_succ le
    rw [firstLevels,(Space.stream_spec xs k _ (Nat.add_sub_of_le ok) _ _).1]
    obtain ⟨valid,_,covered⟩ := level_spec xs k visit _ (P k) Q id
      (ih (by omega)) (step k)
    exact next k ok _ valid covered

private theorem level_bound (xs : List Var) (k : Nat) (visit : List Var → α → α)
    (init : α) (cost : α → Nat) (step : ∀ ys a, cost (visit ys a) ≤ cost a + 1) :
    cost (Space.splits xs k (fun ys _ => visit ys) init) ≤
      cost init + Space.choices xs.length k := by
  induction xs generalizing k visit init with
  | nil =>
    cases k with
    | zero => exact step [] init
    | succ => exact Nat.le_refl _
  | cons x xs ih =>
    cases k with
    | zero => exact step [] init
    | succ k =>
      have left := ih k (fun ys => visit (x :: ys)) init (fun ys => step (x :: ys))
      rw [Space.splits,List.length_cons,Space.choices,← Nat.add_assoc]
      exact Nat.le_trans (ih _ visit _ step) (Nat.add_le_add_right left _)

private def partialSum (n : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => partialSum n k + Space.choices n k

private theorem pascal (n k : Nat) :
    partialSum (n+1) (k+1) = partialSum n k + partialSum n (k+1) := by
  induction k with
  | zero => simp [partialSum,Space.choices]
  | succ k ih =>
    rw [partialSum,ih,Space.choices]
    simp only [partialSum]
    omega

private theorem row_sum (n : Nat) : partialSum n (n+1) = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pascal,ih,partialSum,Space.choices_zero n (n+1) (by omega),
      ih,Nat.add_zero,Nat.pow_succ,Nat.mul_two]

/-- Across all sizes the number of visitor calls is bounded by the
sum of one row of Pascal's triangle, including both endpoints. -/
theorem levels_bound (xs : List Var) (visit : List Var → α → α) (init : α)
    (cost : α → Nat) (step : ∀ ys a, cost (visit ys a) ≤ cost a + 1) :
    cost (levels xs visit init) ≤ cost init + 2 ^ xs.length := by
  rw [levels,← row_sum]
  generalize len : xs.length+1 = n
  have le : n ≤ xs.length+1 := by omega
  clear len
  induction n with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    have ok := Nat.le_of_succ_le_succ le
    rw [firstLevels,(Space.stream_spec xs k _ (Nat.add_sub_of_le ok) _ _).1,
      partialSum,← Nat.add_assoc]
    exact Nat.le_trans (level_bound _ _ visit _ cost step) (Nat.add_le_add_right (ih (by omega)) _)

#print axioms levels_spec
#print axioms levels_bound
#print axioms levelsUntil_eq
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Sparse
