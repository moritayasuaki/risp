import HandlerInputRank

/-!
The size-change checker tracks each argument through lexical scopes.
The false arm of an emptiness test justifies taking a strictly shorter
tail or a smaller unsigned word. Forwarding the whole tuple unchanged
requires a smaller phase.
-/
namespace Risp.HandlerGroup.InputRank
open IOCompiler (Val)

/-- The values supplied to the callee satisfy all recognized facts in
the caller's environment, in the original argument order. -/
inductive Values (l : Locals) : List Expr → List Val → Prop where
  | nil : Values l [] []
  | cons {e v xs vs} (hx : Says l v (fact e)) (ht : Values l xs vs) :
      Values l (e::xs) (v::vs)

def At (r : Rank) (i : Instance) (k : Nat) (l : Locals) : State → Prop
  | .off => True
  | .tracked => l k = r.pick i.1.1 k i.2
  | .positive xs => l k = r.pick i.1.1 k i.2 ∧ 0 < width (r.pick i.1.1 k i.2) ∧
      ∀ j ∈ xs, width (l j) < width (r.pick i.1.1 k i.2)

def Tracks (r : Rank) (i : Instance) (mode : Mode) (l : Locals) : Prop :=
  ∀ k, At r i k l (mode k)

variable {r : Rank} {i : Instance} {mode : Mode} {l : Locals} {xs : List Expr} {vs : List Val}
  {k : Nat} {state : State}

/-- At entry, the arity check identifies every aligned position with
the corresponding local, including in a lifted function. -/
theorem Tracks.start (r : Rank) (i : Instance) (arity : r.arity i.1.1 = i.2.length) :
    Tracks r i .tracked (fun j => i.2[j]?) := by
  intro k
  simp [Mode.tracked, At, Rank.pick, arity]

theorem Tracks.off (r : Rank) (i : Instance) (l : Locals) : Tracks r i .off l :=
  fun _ => trivial

private theorem At.slot_eq (h : At r i k l state) (on : state ≠ .off) :
    l k = r.pick i.1.1 k i.2 := by
  cases state with
  | off => contradiction
  | tracked => exact h
  | positive => exact h.1

private theorem At.drop_lt (h : At r i k l state) (on : state.nonempty = true)
    {v : Val} (hv : Says l v (.tail k) ∨ Says l v (.pred k)) :
    width (some v) < width (r.pick i.1.1 k i.2) := by
  cases state with
  | off | tracked => contradiction
  | positive =>
    have pos := h.2.1
    rw [← h.1] at pos ⊢
    rcases hv with ⟨s,slot,rfl⟩ | ⟨n,slot,rfl⟩
    · rw [slot,width] at pos
      rw [slot,width,width,stringTail_length]
      omega
    · rw [slot,width] at pos
      exact slot.symm ▸ pred_lt n pos

private theorem At.local_lt (h : At r i k l state) {j : Nat}
    (hj : j ∈ state.locals) : width (l j) < width (r.pick i.1.1 k i.2) := by
  cases state with
  | off | tracked => contradiction
  | positive => exact h.2.2 j hj

theorem Tracks.shadow (h : Tracks r i mode l) (idx : Nat) (v : Val)
    {t : Fact} (ev : Says l v t) :
    Tracks r i (shadow idx mode t) (fun j => if idx == j then some v else l j) := by
  intro k
  specialize h k
  unfold InputRank.shadow
  split
  · trivial
  · rename_i ne
    cases state : mode k <;> rw [state] at h
    · trivial
    · simpa [At, Ne.symm ne] using h
    · rename_i xs
      refine ⟨by simpa [Ne.symm ne] using h.1, h.2.1, ?_⟩
      intro j hj
      by_cases same : idx = j
      · subst j
        have smaller : t = .tail k ∨ t = .pred k := by
          by_cases diff : t = .tail k ∨ t = .pred k
          · exact diff
          · rw [if_neg diff] at hj
            simp at hj
        simp only [beq_self_eq_true, ↓reduceIte]
        apply h.drop_lt rfl
        rcases smaller with rfl | rfl
        · exact .inl ev
        · exact .inr ev
      · have old : j ∈ xs := by
          split at hj <;> simp [Ne.symm same,same] at hj <;> exact hj
        simpa [same] using h.2.2 j old

theorem Tracks.guard (h : Tracks r i mode l) {t : Fact} (ev : Says l (.boolean false) t) :
    Tracks r i (guard mode t) l := by
  intro k
  specialize h k
  unfold InputRank.guard
  split
  · rename_i hit
    obtain ⟨tracked, test⟩ := hit
    rw [tracked] at h
    have same := h.slot_eq (by decide)
    refine ⟨same,?_,by simp⟩
    rw [← same]
    rcases test with rfl | rfl
    · obtain ⟨s,found,res⟩ := ev
      rw [found,width]
      have ne : s ≠ "" := by
        rintro rfl
        contradiction
      exact Nat.pos_of_ne_zero (by simpa using ne)
    · obtain ⟨n,found,res⟩ := ev
      rw [found,width]
      exact positive_of_zero_false n res
  · exact h

private theorem Values.lookup (related : Values l xs vs) {j : Nat} {t : Fact}
    (hit : (xs[j]?).map fact = some t) : ∃ v, vs[j]? = some v ∧ Says l v t := by
  induction related generalizing j with
  | nil => simp at hit
  | cons hx _ ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.map_some, Option.some.injEq] at hit
      subst t
      exact ⟨_,rfl,hx⟩
    | succ j => exact ih (j := j) hit

private theorem Values.length (related : Values l xs vs) : xs.length = vs.length := by
  induction related with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Whenever a slot can be proved from the explicit operands, its
value is unchanged by prepending *any* closure environment. This lemma
does not assume the analysis guessed a capture count correctly. -/
theorem pick_captured (related : Values l xs vs) (saved : List Val)
    {name : String} {j : Nat} {t : Fact} (hit : (r.pick name j xs).map fact = some t) :
    ∃ v, r.pick name j (saved ++ vs) = some v ∧ Says l v t := by
  simp only [Rank.pick] at hit ⊢
  split at hit
  · rename_i within
    obtain ⟨v,found,hv⟩ := related.lookup hit
    refine ⟨v,?_,hv⟩
    have count := related.length
    rw [List.length_append, if_pos (by omega), List.getElem?_append_right (by omega)]
    rw [show saved.length + vs.length + j - r.arity name - saved.length =
      xs.length + j - r.arity name by omega]
    exact found
  · contradiction

theorem changeAt_sound (h : Tracks r i mode l) (key : Key) (saved : List Val)
    (related : Values l xs vs) {j : Nat} {b : Bool}
    (ok : changeAt r mode key.1 xs k j = some b) :
    let y := width (r.pick key.1 j (saved ++ vs))
    let x := width (r.pick i.1.1 k i.2)
    if b then y < x else y ≤ x := by
  unfold changeAt at ok
  dsimp only
  cases hit : (r.pick key.1 j xs).map fact with
  | none => simp [hit] at ok
  | some t =>
    obtain ⟨v,found,hv⟩ := pick_captured related saved hit
    rw [found]
    cases t with
    | unknown | empty | zero => simp [hit] at ok
    | tail p =>
      simp [hit] at ok
      obtain ⟨⟨on,rfl⟩,rfl⟩ := ok
      split
      · rename_i positive
        exact (h _).drop_lt positive (.inl hv)
      · obtain ⟨s,slot,rfl⟩ := hv
        rw [← (h _).slot_eq on,slot,width,width,stringTail_length]
        omega
    | pred p =>
      simp [hit] at ok
      obtain ⟨⟨on,rfl⟩,rfl⟩ := ok
      exact (h _).drop_lt on (.inr hv)
    | localArg p =>
      have eq : l p = some v := hv
      simp only [hit] at ok
      split at ok
      · rename_i small
        cases ok
        rw [←eq]
        exact (h k).local_lt small
      · split at ok
        · rename_i same
          cases ok
          obtain ⟨on,rfl⟩ := same
          rw [← (h _).slot_eq on,eq]
          exact Nat.le_refl _
        · contradiction

/-- Only the unchanged prefix must be aligned. At the first strict
drop the remaining values may come from arbitrary host replies. -/
private theorem compare_sound (h : Tracks r i mode l) (key : Key) (saved : List Val)
    (related : Values l xs vs) (caller callee : List Nat)
    (ok : compareSlots r mode key.1 xs (decide (r.phase key.1 < r.phase i.1.1)) caller callee = true) :
    List.Lex (· < ·) (measures r (key,saved ++ vs) callee) (measures r i caller) := by
  induction caller generalizing callee with
  | nil =>
    cases callee with
    | nil =>
      simp only [compareSlots,decide_eq_true_eq] at ok
      exact .rel ok
    | cons => contradiction
  | cons k ks ih =>
    cases callee with
    | nil => contradiction
    | cons j js =>
      change List.Lex (· < ·)
        (width (r.pick key.1 j (saved ++ vs)) :: measures r (key,saved ++ vs) js)
        (width (r.pick i.1.1 k i.2) :: measures r i ks)
      rw [compareSlots] at ok
      cases hit : changeAt r mode key.1 xs k j with
      | none => simp [hit] at ok
      | some b =>
        have rel := changeAt_sound h key saved related hit
        cases b
        · simp only [hit] at ok
          simp only [Bool.false_eq_true, ↓reduceIte] at rel
          rcases Nat.lt_or_eq_of_le rel with lt | eq
          · exact .rel lt
          · rw [eq]
            exact .cons (ih js ok)
        · exact .rel rel

theorem edge_sound (h : Tracks r i mode l) (key : Key) (saved : List Val)
    (ok : edge r i.1.1 mode key.1 xs = true) (related : Values l xs vs) :
    Earlier r (key,saved ++ vs) i := by
  simp only [edge, ordered, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at ok
  dsimp only [Earlier, score]
  rcases ok with lower | ⟨⟨same,len⟩,pass⟩
  · exact Prod.Lex.left _ _ lower
  rw [same]
  exact Prod.Lex.right _ ⟨by simp [measures,len], compare_sound h key saved related _ _ pass⟩

#print axioms pick_captured
#print axioms edge_sound
end Risp.HandlerGroup.InputRank
