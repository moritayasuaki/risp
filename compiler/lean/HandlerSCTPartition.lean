import HandlerSCTBranchBound

/-!
Stream all ways to allocate k tests to the first half. A recursive
call remembers one assignment to the left or right. Both halves keep
their input order. Only a completed allocation constructs the two
lists and passes them to the visitor.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Space

variable {α : Type}

def splits (xs : List Var) (k : Nat) (visit : List Var → List Var → α → α)
    (init : α) : α :=
  match xs, k with
  | _, 0 => visit [] xs init
  | [], _+1 => init
  | x :: xs, k+1 =>
    let first := splits xs k (fun l r => visit (x :: l) r) init
    splits xs (k+1) (fun l r => visit l (x :: r)) first

theorem splits_invariant (xs : List Var) (k : Nat) (visit : List Var → List Var → α → α)
    (init : α) (P : α → Prop) (start : P init)
    (step : ∀ l r, (l ++ r).Perm xs → l.length = k → ∀ a, P a → P (visit l r a)) :
    P (splits xs k visit init) := by
  induction xs generalizing k visit init with
  | nil =>
    cases k with
    | zero => exact step [] [] .rfl rfl init start
    | succ => exact start
  | cons x xs ih =>
    cases k with
    | zero => exact step [] _ .rfl rfl init start
    | succ k =>
      rw [splits]
      refine ih _ _ _ (ih _ _ _ start ?_) ?_
      · intro l r perm len
        exact step (x :: l) r (perm.cons x) (congrArg Nat.succ len)
      · intro l r perm len
        exact step l (x :: r) (List.perm_middle.trans (perm.cons x)) len

private theorem covers (xs : List Var) (k : Nat) (visit : List Var → List Var → α → α)
    (init : α) (P Q : α → Prop) (start : P init)
    (step : ∀ l r, (l ++ r).Perm xs → l.length = k → ∀ a, P a →
      P (visit l r a) ∧ (Q a → Q (visit l r a)))
    (u v : List Var) (perm : (u ++ v).Perm xs) (len : u.length = k)
    (hit : ∀ l r, (l ++ r).Perm xs → l.length = k → ∀ a, P a →
      u.Perm l → v.Perm r → Q (visit l r a)) :
    Q (splits xs k visit init) := by
  induction xs generalizing k visit init u v with
  | nil =>
    have zero := perm.length_eq
    simp at zero
    obtain ⟨rfl,rfl⟩ := zero
    subst k
    exact hit [] [] .rfl rfl init start .rfl .rfl
  | cons x xs ih =>
    cases k with
    | zero =>
      obtain rfl := List.length_eq_zero_iff.mp len
      exact hit [] _ .rfl rfl init start .rfl perm
    | succ k =>
      let left := fun l r => visit (x :: l) r
      have leftStep (l r) (p : (l ++ r).Perm xs) (e : l.length = k) (a) (ha : P a) :
          P (left l r a) ∧ (Q a → Q (left l r a)) :=
        step (x :: l) r (p.cons x) (congrArg Nat.succ e) _ ha
      have first := splits_invariant xs k left init P start fun l r p e a ha =>
        (leftStep l r p e a ha).1
      let right := fun l r => visit l (x :: r)
      have rightStep (l r) (p : (l ++ r).Perm xs) (e : l.length = k+1) (a) (ha : P a) :
          P (right l r a) ∧ (Q a → Q (right l r a)) :=
        step _ _ (List.perm_middle.trans (p.cons x)) e _ ha
      rw [splits]
      have mem := perm.mem_iff.mpr List.mem_cons_self
      rcases List.mem_append.mp mem with hu | hv
      · have move := List.perm_cons_erase hu
        have tail : (u.erase x ++ v).Perm xs :=
          ((move.append_right v).symm.trans perm).cons_inv
        have shorter : (u.erase x).length = k := by
          rw [List.length_erase_of_mem hu,len]; rfl
        have found : Q (splits xs k left init) := by
          refine ih k left init start leftStep _ _ tail shorter ?_
          intro l r p e a ha pl pr
          exact hit (x :: l) r (p.cons x) (congrArg Nat.succ e) _ ha (move.trans (pl.cons x)) pr
        refine (splits_invariant xs (k+1) right _ (fun a => P a ∧ Q a)
          ⟨first,found⟩ ?_).2
        intro l r p e a ha
        have keep := rightStep l r p e a ha.1
        exact ⟨keep.1,keep.2 ha.2⟩
      · have move := List.perm_cons_erase hv
        have tail : (u ++ v.erase x).Perm xs :=
          (((move.append_left u).trans List.perm_middle).symm.trans perm).cons_inv
        refine ih (k+1) right _ first rightStep _ _ tail len ?_
        intro l r p e a ha pl pr
        exact hit _ _ (List.perm_middle.trans (p.cons x)) e _ ha pl (move.trans (pr.cons x))

theorem splits_spec (xs : List Var) (k : Nat) (visit : List Var → List Var → α → α)
    (init : α) (P : α → Prop) (Q : α → List Var → Prop) (start : P init)
    (step : ∀ l r, (l ++ r).Perm xs → l.length = k → ∀ a, P a →
      P (visit l r a) ∧ (∀ ys, Q a ys → Q (visit l r a) ys) ∧
      ∀ u v, u.Perm l → v.Perm r → Q (visit l r a) (u ++ v)) :
    let out := splits xs k visit init
    P out ∧ ∀ ys, ys.Perm xs → k ≤ xs.length → Q out ys := by
  refine ⟨splits_invariant xs k visit init P start (fun l r p e a h => (step l r p e a h).1),?_⟩
  intro ys perm le
  have len := List.length_take_of_le (show k ≤ ys.length by rwa [perm.length_eq])
  refine covers xs k visit init P (fun a => Q a ys) start ?_
    (ys.take k) (ys.drop k) (by rw [List.take_append_drop]; exact perm) len ?_
  · intro l r p e a h
    exact ⟨(step l r p e a h).1,(step l r p e a h).2.1 ys⟩
  · intro l r p e a h pl pr
    simpa only [List.take_append_drop] using (step l r p e a h).2.2 _ _ pl pr

/-- The recursion explores at most one leaf per binary assignment.
There is no stored collection of all partitions. -/
theorem splits_bound (xs : List Var) (k : Nat) (visit : List Var → List Var → α → α)
    (init : α) (cost : α → Nat) (b : Nat)
    (step : ∀ l r, (l ++ r).Perm xs → l.length = k → ∀ a, cost (visit l r a) ≤ cost a + b) :
    cost (splits xs k visit init) ≤ cost init + 2 ^ xs.length * b := by
  induction xs generalizing k visit init with
  | nil =>
    cases k with
    | zero => simpa [splits] using step [] [] .rfl rfl init
    | succ => exact Nat.le_add_right _ _
  | cons x xs ih =>
    cases k with
    | zero =>
      have one : 1 ≤ 2 ^ (x :: xs).length := Nat.two_pow_pos _
      exact Nat.le_trans (step [] _ .rfl rfl init)
        (Nat.add_le_add_left (by simpa only [Nat.one_mul] using Nat.mul_le_mul_right b one) _)
    | succ k =>
      let left := fun l r => visit (x :: l) r
      let right := fun l r => visit l (x :: r)
      have first := ih k left init fun l r p e =>
        step (x :: l) r (p.cons x) (congrArg Nat.succ e)
      have second := ih (k+1) right (splits xs k left init) fun l r p e =>
        step l (x :: r) (List.perm_middle.trans (p.cons x)) e
      rw [splits,List.length_cons,Nat.pow_succ,Nat.mul_two,Nat.add_mul,← Nat.add_assoc]
      exact Nat.le_trans second (Nat.add_le_add_right first _)

/-- Proof-only instrumentation for the streaming iterator. The children
run sequentially, so their node counts add but only the larger depth
contributes to the peak. Each suspended frame remembers a test and a
choice of side. Visitor work is accounted separately by its caller. -/
structure SplitProfile (α : Type) where
  result : α
  depth : Nat
  calls : Nat

def profile (xs : List Var) (k : Nat) (visit : List Var → List Var → α → α)
    (init : α) : SplitProfile α :=
  match xs, k with
  | _, 0 => ⟨visit [] xs init,1,1⟩
  | [], _+1 => ⟨init,1,1⟩
  | x :: xs, k+1 =>
    let first := profile xs k (fun l r => visit (x :: l) r) init
    let second := profile xs (k+1) (fun l r => visit l (x :: r)) first.result
    ⟨second.result, 1 + max first.depth second.depth, 1 + first.calls + second.calls⟩

theorem splits_profile (xs : List Var) (k : Nat) (visit : List Var → List Var → α → α)
    (init : α) :
    let p := profile xs k visit init
    p.result = splits xs k visit init ∧
      p.depth ≤ xs.length + 1 ∧ p.calls < 2 ^ (xs.length + 1) := by
  induction xs generalizing k visit init with
  | nil => cases k <;> exact ⟨rfl,Nat.le_refl _,Nat.lt_succ_self 1⟩
  | cons x xs ih =>
    cases k with
    | zero =>
      have := Nat.two_pow_pos (x :: xs).length
      refine ⟨rfl, Nat.succ_le_succ (Nat.zero_le _), ?_⟩
      rw [Nat.pow_succ]
      change 1 < _
      omega
    | succ k =>
      let left := fun l r => visit (x :: l) r
      let right := fun l r => visit l (x :: r)
      let first := profile xs k left init
      obtain ⟨eq₁,depth₁,calls₁⟩ := ih k left init
      obtain ⟨eq₂,depth₂,calls₂⟩ := ih (k+1) right first.result
      simp only [profile,splits,List.length_cons]
      refine ⟨eq₂.trans (congrArg (splits xs (k+1) right) eq₁),?_,?_⟩
      · rw [Nat.add_comm 1]
        exact Nat.succ_le_succ (Nat.max_le.mpr ⟨depth₁,depth₂⟩)
      · rw [Nat.pow_succ _ (xs.length+1),Nat.mul_two,Nat.add_comm 1]
        exact Nat.add_lt_add_of_le_of_lt (Nat.succ_le_of_lt calls₁) calls₂

def choices : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choices n k + choices n (k+1)

theorem choices_zero (n k : Nat) (h : n < k) : choices n k = 0 := by
  induction n generalizing k with
  | zero => cases k with
    | zero => omega
    | succ => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ k => rw [choices,ih k (by omega),ih (k+1) (by omega)]

private theorem full_count (n : Nat) : choices n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choices,ih,choices_zero n _ (by omega)]

private theorem overfull (xs : List Var) (k : Nat) (h : xs.length < k)
    (visit : List Var → List Var → α → α) (init : α) : splits xs k visit init = init := by
  induction xs generalizing k visit init with
  | nil => cases k with
    | zero => omega
    | succ => rfl
  | cons x xs ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [List.length_cons] at h
      rw [splits,ih k (by omega),ih (k+1) (by omega)]

private theorem full (xs : List Var) (visit : List Var → List Var → α → α)
    (init : α) : splits xs xs.length visit init = visit xs [] init := by
  induction xs generalizing visit with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons,splits,overfull _ _ (by omega),ih]

/-- Carry both remaining capacities. Once either is full there is
exactly one completion. No subtree contains an impossible allocation. -/
def stream (xs : List Var) (k r : Nat)
    (visit : List Var → List Var → α → α) (init : α) : α :=
  match k, r, xs with
  | 0, _, _ => visit [] xs init
  | _+1, 0, _ => visit xs [] init
  | _+1, _+1, [] => init
  | k+1, r+1, x :: xs =>
    let a := stream xs k (r+1) (fun l h => visit (x :: l) h) init
    stream xs (k+1) r (fun l h => visit l (x :: h)) a

def streamProfile (xs : List Var) (k r : Nat)
    (visit : List Var → List Var → α → α) (init : α) : SplitProfile α :=
  match k, r, xs with
  | 0, _, _ => ⟨visit [] xs init,1,1⟩
  | _+1, 0, _ => ⟨visit xs [] init,1,1⟩
  | _+1, _+1, [] => ⟨init,1,1⟩
  | k+1, r+1, x :: xs =>
    let a := streamProfile xs k (r+1) (fun l h => visit (x :: l) h) init
    let b := streamProfile xs (k+1) r (fun l h => visit l (x :: h)) a.result
    ⟨b.result,1 + max a.depth b.depth,1 + a.calls + b.calls⟩

/-- The visitor and its accumulator are arbitrary, so this preserves
order, ties and all effects on the incumbent. For t trials the entire
iterator has exactly 2t-1 calls, including the root. -/
theorem stream_spec (xs : List Var) (k r : Nat) (len : k+r = xs.length)
    (visit : List Var → List Var → α → α) (init : α) :
    let p := streamProfile xs k r visit init
    stream xs k r visit init = splits xs k visit init ∧
    p.result = stream xs k r visit init ∧ p.depth ≤ xs.length + 1 ∧
    p.calls + 1 = 2 * choices xs.length k := by
  induction xs generalizing k r visit init with
  | nil =>
    simp only [List.length_nil] at len
    obtain ⟨rfl,rfl⟩ := Nat.add_eq_zero_iff.mp len
    exact ⟨rfl,rfl,Nat.le_refl _,rfl⟩
  | cons x xs ih =>
    cases k with
    | zero => exact ⟨rfl,rfl,Nat.succ_pos _,rfl⟩
    | succ k =>
      cases r with
      | zero =>
        have size : k+1 = (x :: xs).length := len
        refine ⟨?_,rfl,Nat.succ_pos _,?_⟩
        · rw [stream,size,full]
        · simp only [streamProfile,size,full_count]
      | succ r =>
        rw [List.length_cons] at len
        let l := fun a b => visit (x :: a) b
        let h := fun a b => visit a (x :: b)
        obtain ⟨sl,el,dl,cl⟩ := ih k (r+1) (by omega) l init
        obtain ⟨sr,er,dr,cr⟩ := ih (k+1) r (by omega) h (stream xs k (r+1) l init)
        simp only [l,h] at sl el dl cl sr er dr cr
        rw [stream,splits,streamProfile]
        simp only [← sl,el,er,List.length_cons,choices]
        exact ⟨sr,trivial,by omega,by omega⟩

def halves (xs : List Var) (visit : List Var → List Var → α → α) (init : α) :=
  stream xs (xs.length/2) (xs.length-xs.length/2) visit init

theorem halves_eq (xs : List Var) (visit : List Var → List Var → α → α) (init : α) :
    halves xs visit init = splits xs (xs.length/2) visit init :=
  (stream_spec xs (xs.length/2) _ (Nat.add_sub_of_le (by omega)) visit init).1

#print axioms stream_spec
#print axioms halves_eq
#print axioms splits_spec
#print axioms splits_bound
#print axioms splits_profile
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Space
