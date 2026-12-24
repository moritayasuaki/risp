import HandlerStringWord

/-!
Splitting a word equation at its first unmatched part. A substitution
rewrites *all* occurrences in all comparisons on this path. The same
variable can then name the unconsumed suffix. This is a local change of
assignment inside the solver, independent of read allocation in the tree.
-/
namespace Risp.HandlerGroup.Strings

abbrev Test := Word × Word × Bool

def Consistent (w : World) (t : Test) : Prop :=
  eval w t.1 = eval w t.2.1 ↔ t.2.2 = true

def Satisfies (w : World) (ts : List Test) := ∀ t ∈ ts, Consistent w t

abbrev Rewrite := Word → Word

def rewriteTest (f : Rewrite) (t : Test) : Test :=
  (f t.1, f t.2.1, t.2.2)

/-- A new assignment realizes every word's original value after rewriting. -/
def Realizable (w : World) (f : Rewrite) :=
  ∃ z : World, ∀ x, eval z (f x) = eval w x

def cost (w : World) := (w.map (fun s => s.toList.length)).sum

/-- Consuming a nonempty prefix strictly decreases an assignment's cost.
This is the progress condition for pruning repeated equation states. -/
def Shrinks (w : World) (f : Rewrite) :=
  ∃ z : World, cost z < cost w ∧ ∀ x, eval z (f x) = eval w x

theorem Shrinks.realizable {w : World} {f : Rewrite} (r : Shrinks w f) : Realizable w f := by
  obtain ⟨z,_,same⟩ := r
  exact ⟨z,same⟩

private theorem rewrite_same {w z : World} {ts : List Test} {f : Rewrite}
    (same : ∀ x, eval z (f x) = eval w x) (h : Satisfies w ts) :
    Satisfies z (ts.map (rewriteTest f)) := by
  intro t ht
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp ht
  simp only [Consistent, rewriteTest, same]
  exact h u hu

theorem Realizable.transport {w : World} {ts : List Test} {f : Rewrite}
    (r : Realizable w f) (h : Satisfies w ts) :
    ∃ z, Satisfies z (ts.map (rewriteTest f)) := by
  obtain ⟨z,same⟩ := r
  exact ⟨z,rewrite_same same h⟩

theorem Shrinks.transport {w : World} {ts : List Test} {f : Rewrite}
    (r : Shrinks w f) (h : Satisfies w ts) :
    ∃ z, cost z < cost w ∧ Satisfies z (ts.map (rewriteTest f)) := by
  obtain ⟨z,less,same⟩ := r
  exact ⟨z,less,rewrite_same same h⟩

def substVar (i : Nat) (rhs : Word) (x : Word) : Word :=
  x.flatMap fun a => if a == .var i then rhs else [a]

private theorem subst_eq {w z : World} {i : Nat} {rhs : Word}
    (old : ∀ j, i ≠ j → chars z (.var j) = chars w (.var j))
    (replaced : eval z rhs = chars w (.var i)) (x : Word) :
    eval z (substVar i rhs x) = eval w x := by
  induction x with
  | nil => rfl
  | cons a x ih =>
    unfold eval substVar at *
    rw [List.flatMap_cons, List.flatMap_append, ih, List.flatMap_cons (x := a)]
    split
    · rename_i same
      rw [eq_of_beq same, replaced]
    · rename_i other
      cases a with
      | text c => rfl
      | var j =>
        have ne : i ≠ j := by rintro rfl; exact other (by simp)
        simp [old j ne]

theorem substVar_sound {w : World} {i : Nat} {rhs : Word}
    (h : eval w [.var i] = eval w rhs) (x : Word) :
    eval w (substVar i rhs x) = eval w x := by
  exact subst_eq (fun _ _ => rfl) (by simpa [eval] using h.symm) x

private theorem removePrefix {w : World} {i : Nat} {p : Part} {rest : List Char}
    (ne : p ≠ .var i) (h : chars w (.var i) = chars w p ++ rest) :
    ∀ x, eval (w.set i (String.ofList rest)) (substVar i [p, .var i] x) = eval w x := by
  let z := w.set i (String.ofList rest)
  have old : ∀ j, i ≠ j → chars z (.var j) = chars w (.var j) := by
    intro j diff
    simp only [z, chars, List.getElem?_set_ne diff]
  have head : chars z p = chars w p := by
    cases p with
    | text => rfl
    | var j => exact old j (by rintro rfl; contradiction)
  have tail : chars z (.var i) = rest := by
    by_cases hi : i < w.length
    · simp [chars, z, List.getElem?_set_self hi]
    · have nil : chars w (.var i) = [] := by
        simp [chars, List.getElem?_eq_none (Nat.le_of_not_gt hi)]
      rw [nil] at h
      rw [(List.eq_nil_of_append_eq_nil h.symm).2]
      simp [z, chars, hi]
  exact subst_eq (z := z) old (by simp only [eval, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, head, tail, h])

private theorem shorter {w : World} {i : Nat} {c : Char} {rest : List Char}
    (h : chars w (.var i) = c :: rest) :
    cost (w.set i (String.ofList rest)) < cost w := by
  induction w generalizing i with
  | nil => simp [chars] at h
  | cons s w ih =>
    cases i with
    | zero =>
      simp only [chars, List.getElem?_cons_zero, Option.getD_some] at h
      simp [cost, h]
    | succ i =>
      have smaller := ih (i := i) (by simpa [chars] using h)
      simp [cost] at smaller ⊢
      exact smaller

/-- Opposite a letter, the unknown is empty or starts with that letter.
Opposite another unknown, one value must be a prefix of the other. -/
def branch : Word → Word → Option (Rewrite × Rewrite)
  | .var i :: _, .text c :: _ | .text c :: _, .var i :: _ =>
      some (substVar i [], substVar i [.text c, .var i])
  | .var i :: _, .var j :: _ =>
      if i == j then none else
        some (substVar i [.var j, .var i], substVar j [.var i, .var j])
  | _, _ => none

def letterSplit : Word → Word → Bool
  | .var _ :: _, .text _ :: _ | .text _ :: _, .var _ :: _ => true
  | _, _ => false

private theorem letter {w : World} {i : Nat} {c : Char} {xs ys : Word}
    (eq : eval w (.var i :: xs) = eval w (.text c :: ys)) :
    Realizable w (substVar i []) ∨ Shrinks w (substVar i [.text c, .var i]) := by
  simp only [eval, List.flatMap_cons, show chars w (.text c) = [c] from rfl,
    List.singleton_append] at eq
  rcases List.cons_eq_append_iff.mp eq.symm with ⟨empty,_⟩ | ⟨rest,head,_⟩
  · left
    exact ⟨w, subst_eq (fun _ _ => rfl) empty.symm⟩
  · right
    exact ⟨_, shorter head, removePrefix (rest := rest) (by simp) head⟩

theorem branch_progress {w : World} {x y : Word} {l r : Rewrite}
    (eq : eval w x = eval w y) (hit : branch x y = some (l,r))
    (lit : letterSplit x y = true) : Realizable w l ∨ Shrinks w r := by
  unfold branch at hit
  split at hit <;> try contradiction
  · cases hit
    exact letter eq
  · cases hit
    exact letter eq.symm

theorem branch_sound {w : World} {x y : Word} {l r : Rewrite}
    (eq : eval w x = eval w y) (hit : branch x y = some (l,r)) :
    Realizable w l ∨ Realizable w r := by
  unfold branch at hit
  split at hit <;> try contradiction
  · cases hit
    exact (letter eq).imp_right Shrinks.realizable
  · cases hit
    exact (letter eq.symm).imp_right Shrinks.realizable
  · split at hit
    · contradiction
    · rename_i diff
      cases hit
      simp only [eval, List.flatMap_cons] at eq
      rcases List.append_eq_append_iff.mp eq with ⟨rest,head,_⟩ | ⟨rest,head,_⟩
      · right
        exact ⟨_,removePrefix (rest := rest) (by simp_all) head⟩
      · left
        exact ⟨_,removePrefix (rest := rest) (by simp_all [ne_comm]) head⟩

#print axioms branch_progress
#print axioms branch_sound
end Risp.HandlerGroup.Strings
