import HandlerSCTFrontier

/-!
A Boolean variable per slot selects the weak fixed points of a failing
self-graph. Once selected, each slot checks its arc independently. The
same root assignment must satisfy the entire graph.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD

/-- A marked slot must be a weak self-reference. An unmarked slot
can be unknown or point to a marked slot inside the current graph. -/
def allowed (n : Nat) (r : Nat → Bool) (i : Nat) (a : Arc) : Bool :=
  if r i then decide (a = some (i,false)) else
    match a with
    | none => true
    | some (k,_) => decide (k < n) && r k

/-- Interpret a graph as a conjunction of slot/arc variables. -/
def Accept (v : Nat → Arc → Bool) (i : Nat) : List Arc → Prop
  | [] => True
  | a :: xs => v i a = true ∧ Accept v (i+1) xs

theorem Accept.map_iff (f : Arc → Arc) (v : Nat → Arc → Bool) (i : Nat) (xs : List Arc) :
    Accept v i (xs.map f) ↔ Accept (fun j a => v j (f a)) i xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,Accept,ih]

theorem Accept.iff_lookup (v : Nat → Arc → Bool) (xs : List Arc) :
    Accept v 0 xs ↔ ∀ j a, xs[j]? = some a → v j a = true := by
  suffices aux : ∀ i, Accept v i xs ↔ ∀ j a, xs[j]? = some a → v (i+j) a = true by
    simpa only [Nat.zero_add] using aux 0
  induction xs with
  | nil => simp [Accept]
  | cons x xs ih =>
    intro i
    rw [Accept,ih]
    constructor
    · rintro ⟨h,t⟩ (_ | j) a hit
      · cases hit
        exact h
      · simpa only [Nat.add_right_comm i 1 j,Nat.add_assoc] using t j a hit
    · intro h
      refine ⟨h 0 _ rfl,fun j a hit => ?_⟩
      rw [Nat.add_right_comm,Nat.add_assoc]
      exact h (j+1) a hit

/-- Setting just the variables of one graph tests exact membership
among graphs of the same width. -/
theorem exact_iff (xs ys : List Arc) (len : ys.length = xs.length) :
    Accept (fun i a => decide (xs[i]? = some a)) 0 ys ↔ ys = xs := by
  simp only [Accept.iff_lookup,decide_eq_true_eq]
  constructor
  · intro h
    refine List.ext_getElem len fun i hy hx => ?_
    have hit := h i _ (List.getElem?_eq_getElem hy)
    rw [List.getElem?_eq_getElem hx] at hit
    exact (Option.some.inj hit).symm
  · rintro rfl _ _ hit
    exact hit

/-- Satisfiability after root substitution witnesses precisely the
idempotents lacking a strict diagonal. -/
theorem bad_iff (xs : List Arc) :
    xs.all (Frontier.fixed xs) = true ↔ ∃ r : Nat → Bool, Accept (allowed xs.length r) 0 xs := by
  simp only [List.all_eq_true,Accept.iff_lookup]
  constructor
  · intro bad
    let r := fun (i : Nat) => decide (xs[i]? = some (some (i,false)))
    refine ⟨r,fun i a hit => ?_⟩
    unfold allowed
    split
    · rename_i root
      exact decide_eq_true (Option.some.inj (hit.symm.trans (of_decide_eq_true root)))
    · rcases a with _ | ⟨k,s⟩
      · rfl
      have mark : r k = true := bad _ (List.mem_of_getElem? hit)
      have bound := (List.getElem?_eq_some_iff.mp (of_decide_eq_true mark)).choose
      exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true bound,mark⟩
  · rintro ⟨r,ok⟩ (_ | ⟨k,s⟩) mem
    · rfl
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    have slot := ok i _ hit
    unfold allowed at slot
    split at slot
    · obtain ⟨rfl,rfl⟩ : k = i ∧ s = false := by simpa using slot
      exact decide_eq_true hit
    · obtain ⟨bound,mark⟩ : k < xs.length ∧ r k = true := by simpa using slot
      have atK := List.getElem?_eq_getElem (l := xs) bound
      have root := ok k _ atK
      simp only [allowed,mark,if_true,decide_eq_true_eq] at root
      exact decide_eq_true (atK.trans (congrArg some root))

#print axioms bad_iff
#print axioms exact_iff
#print axioms Accept.map_iff

end Risp.HandlerGroup.SizeChange.ROBDD
