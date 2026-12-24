import HandlerSCTPartition

/-!
A rolling table only needs one level of the subset lattice at a time.
The visitor receives both the ordered key and its complement, avoiding
a second scan to reconstruct the tests still available. An overflowing
table stops the iterator before it enters another subtree.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Bellman

variable {α : Type}

def streamUntil (xs : List Var) (k r : Nat)
    (visit : List Var → List Var → α → α) (init : α) (halt : α → Bool) : α :=
  match k, r, xs with
  | 0, _, _ => visit [] xs init
  | _+1, 0, _ => visit xs [] init
  | _+1, _+1, [] => init
  | k+1, r+1, x :: xs =>
    let first := streamUntil xs k (r+1) (fun ys => visit (x :: ys)) init halt
    if halt first then first
    else streamUntil xs (k+1) r (fun ys rest => visit ys (x :: rest)) first halt

private theorem stream_stopped (xs : List Var) (k r : Nat)
    (visit : List Var → List Var → α → α) (init : α)
    (fixed : ∀ ys rest, visit ys rest init = init) :
    Space.stream xs k r visit init = init := by
  induction xs generalizing k r visit with
  | nil => cases k <;> cases r <;> simp [Space.stream,fixed]
  | cons x xs ih =>
    cases k with
    | zero => exact fixed _ _
    | succ k =>
      cases r with
      | zero => exact fixed _ _
      | succ r =>
        rw [Space.stream,ih k (r+1) (fun ys => visit (x :: ys)) (fun ys => fixed _)]
        exact ih _ _ _ (fun ys rest => fixed ys (x :: rest))

/-- Once the accumulator is fixed, omitting subsequent visits leaves
the entire result unchanged, including any counters. -/
theorem streamUntil_eq (xs : List Var) (k r : Nat)
    (visit : List Var → List Var → α → α) (init : α) (halt : α → Bool)
    (stops : ∀ ys rest a, halt a = true → visit ys rest a = a) :
    streamUntil xs k r visit init halt = Space.stream xs k r visit init := by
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
          exact (stream_stopped _ _ _ _ _ (fun ys rest => stops ys (x :: rest) _ done)).symm
        · exact ih _ _ _ _ (fun ys rest => stops ys (x :: rest))

private theorem splits_keys (xs : List Var) (k : Nat) (visit : List Var → List Var → α → α)
    (init : α) (P : α → Prop) (Q : List Var → α → Prop) (key : List Var → List Var)
    (start : P init)
    (step : ∀ ys rest, ys.Sublist xs → ys.length = k → (ys ++ rest).Perm xs → ∀ a, P a →
      P (visit ys rest a) ∧ Q (key ys) (visit ys rest a) ∧ ∀ zs, Q zs a → Q zs (visit ys rest a)) :
    let out := Space.splits xs k visit init
    P out ∧ (∀ zs, Q zs init → Q zs out) ∧
      ∀ ys, ys.Sublist xs → ys.length = k → Q (key ys) out := by
  induction xs generalizing k visit key init with
  | nil =>
    cases k with
    | zero =>
      obtain ⟨ok,hit,keep⟩ := step [] [] .slnil rfl .rfl init start
      exact ⟨ok,keep,fun ys sub _ => by rw [List.sublist_nil.mp sub]; exact hit⟩
    | succ k =>
      refine ⟨start,fun _ h => h,?_⟩
      intro ys sub len
      simp [List.sublist_nil.mp sub] at len
  | cons x xs ih =>
    cases k with
    | zero =>
      obtain ⟨ok,hit,keep⟩ := step [] _ (List.nil_sublist _) rfl .rfl init start
      exact ⟨ok,keep,fun ys _ len => List.length_eq_zero_iff.mp len ▸ hit⟩
    | succ k =>
      obtain ⟨left,keepL,hitL⟩ := ih k (fun ys => visit (x :: ys)) init
        (fun ys => key (x :: ys)) start (fun ys rest sub len perm =>
          step (x :: ys) rest (sub.cons_cons x) (congrArg Nat.succ len) (perm.cons x))
      obtain ⟨right,keepR,hitR⟩ := ih (k+1) (fun ys rest => visit ys (x :: rest)) _ key left
        (fun ys rest sub len perm =>
          step ys (x :: rest) (sub.cons x) len (List.perm_middle.trans (perm.cons x)))
      refine ⟨right,fun zs h => keepR zs (keepL zs h),?_⟩
      intro ys sub len
      rcases List.sublist_cons_iff.mp sub with tail | ⟨zs,rfl,tail⟩
      · exact hitR ys tail len
      · exact keepR _ (hitL zs tail (Nat.succ.inj len))

/-- The level establishes the key property for every sublist of the
requested length, with the exact list order used for lookups. -/
theorem level_spec (xs : List Var) (k : Nat) (le : k ≤ xs.length)
    (visit : List Var → List Var → α → α) (init : α)
    (P : α → Prop) (Q : List Var → α → Prop) (start : P init)
    (step : ∀ ys rest, ys.Sublist xs → ys.length = k → (ys ++ rest).Perm xs → ∀ a, P a →
      P (visit ys rest a) ∧ Q ys (visit ys rest a) ∧ ∀ zs, Q zs a → Q zs (visit ys rest a)) :
    let out := Space.stream xs k (xs.length-k) visit init
    P out ∧ (∀ zs, Q zs init → Q zs out) ∧
      ∀ ys, ys.Sublist xs → ys.length = k → Q ys out := by
  rw [(Space.stream_spec xs k _ (Nat.add_sub_of_le le) visit init).1]
  exact splits_keys xs k visit init P Q id start step

private theorem splits_bound (xs : List Var) (k : Nat) (visit : List Var → List Var → α → α)
    (init : α) (cost : α → Nat) (step : ∀ ys rest a, cost (visit ys rest a) ≤ cost a + 1) :
    cost (Space.splits xs k visit init) ≤ cost init + Space.choices xs.length k := by
  induction xs generalizing k visit init with
  | nil =>
    cases k with
    | zero => exact step [] [] init
    | succ => exact Nat.le_refl _
  | cons x xs ih =>
    cases k with
    | zero => exact step [] _ init
    | succ k =>
      have left := ih k (fun ys => visit (x :: ys)) init (fun ys => step (x :: ys))
      rw [Space.splits,List.length_cons,Space.choices,← Nat.add_assoc]
      refine Nat.le_trans (ih _ _ _ ?_) (Nat.add_le_add_right left _)
      exact fun ys rest => step ys (x :: rest)

theorem level_bound (xs : List Var) (k : Nat) (le : k ≤ xs.length)
    (visit : List Var → List Var → α → α) (init : α)
    (cost : α → Nat) (step : ∀ ys rest a, cost (visit ys rest a) ≤ cost a + 1) :
    cost (Space.stream xs k (xs.length-k) visit init) ≤ cost init + Space.choices xs.length k := by
  rw [(Space.stream_spec xs k _ (Nat.add_sub_of_le le) visit init).1]
  exact splits_bound xs k visit init cost step

/-- For the induction on the row, add the previous row's k-th entry
to the running cost. Pascal's identity then doubles the unit price. -/
private theorem scaled (n b : Nat) (cost : Nat → Nat)
    (step : ∀ k, k+1 ≤ n → cost (k+1) ≤ cost k + b * Space.choices n (k+1)) :
    cost n + b ≤ cost 0 + b * 2^n := by
  induction n generalizing b cost with
  | zero => simp
  | succ n ih =>
    have prior := ih (b+b) (fun k => cost k + b * Space.choices n k) (by
      intro k le
      have bound := step k (by omega)
      rw [Space.choices,Nat.mul_add] at bound
      simp only [Nat.add_mul]
      omega)
    have last := step n (Nat.le_refl _)
    rw [Space.choices,Space.choices_zero n (n+1) (by omega),Nat.add_zero (Space.choices n n)] at last
    simp only [Space.choices.eq_1,Nat.mul_one,Nat.add_mul] at prior
    rw [Nat.pow_succ,← Nat.mul_assoc,Nat.mul_two]
    omega

/-- Sizes one through n exclude the empty key, which the initial
table represents for free. This includes the case n = 0. -/
theorem levels_bound (n : Nat) (cost : Nat → Nat)
    (step : ∀ k, k+1 ≤ n → cost (k+1) ≤ cost k + Space.choices n (k+1)) :
    cost n + 1 ≤ cost 0 + 2^n := by
  simpa only [Nat.one_mul] using scaled n 1 cost (by simpa only [Nat.one_mul] using step)

#print axioms streamUntil_eq
#print axioms level_spec
#print axioms level_bound
#print axioms levels_bound
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Bellman
