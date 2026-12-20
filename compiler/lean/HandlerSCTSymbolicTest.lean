import HandlerSCTDiagram

/-!
An idempotent without strict descent has a weak self-arc at every
origin it uses. Mark all slots allowing such an arc in one pass.
Each domain must then offer either an unknown arc or an arc pointing
to a marked slot. This tests a whole product without expanding it.
-/
namespace Risp.HandlerGroup.SizeChange.Symbolic

variable {ds : Domains} {xs : List Arc}

theorem Represents.lookup (r : Represents ds xs) {i : Nat} {a : Arc}
    (hit : xs[i]? = some a) : ∃ d, ds[i]? = some d ∧ a ∈ d := by
  induction ds generalizing xs i with
  | nil => cases xs <;> contradiction
  | cons d ds ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hit
        exact ⟨d,rfl,hit ▸ r.1⟩
      | succ i => exact ih (i := i) r.2 hit

theorem Represents.atSlot (r : Represents ds xs) {i : Nat} {d : List Arc}
    (hit : ds[i]? = some d) : ∃ a, xs[i]? = some a ∧ a ∈ d := by
  induction ds generalizing xs i with
  | nil => contradiction
  | cons h ds ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hit
        exact ⟨x,rfl,hit ▸ r.1⟩
      | succ i => exact ih (i := i) r.2 hit

private def roots (ds : Domains) : Array Bool :=
  (ds.zipIdx.map fun (d,i) => decide (some (i,false) ∈ d)).toArray

private def allowed (marks : Array Bool) : Arc → Bool
  | none => true
  | some (i,_) => marks[i]?.getD false

private theorem allowed_iff {i : Nat} {s : Bool} :
    allowed (roots ds) (some (i,s)) = true ↔
      ∃ d, ds[i]? = some d ∧ some (i,false) ∈ d := by
  rw [allowed, roots, List.getElem?_toArray, List.getElem?_map, List.getElem?_zipIdx]
  cases ds[i]? <;> simp

/-- Select an allowed arc per slot, preferring a given arc where
possible. This provides simultaneous witnesses for all weak roots. -/
private theorem selectArcs (p : Arc → Bool) (pref : Nat → Arc)
    (all : ∀ d ∈ ds, ∃ a ∈ d, p a = true)
    (valid : ∀ i d, ds[i]? = some d → pref i ∈ d → p (pref i) = true) :
    ∃ xs, Represents ds xs ∧ (∀ a ∈ xs, p a = true) ∧
      ∀ i d, ds[i]? = some d → pref i ∈ d → xs[i]? = some (pref i) := by
  induction ds generalizing pref with
  | nil => exact ⟨[],trivial,by simp,by simp⟩
  | cons d ds ih =>
    obtain ⟨xs,rep,ok,selected⟩ := ih (fun i => pref (i+1))
      (fun e he => all e (.tail _ he)) (fun i => valid (i+1))
    have head : ∃ a ∈ d, p a = true ∧ (pref 0 ∈ d → a = pref 0) := by
      by_cases havePref : pref 0 ∈ d
      · exact ⟨_,havePref,valid 0 d rfl havePref,fun _ => rfl⟩
      obtain ⟨a,mem,h⟩ := all d List.mem_cons_self
      exact ⟨a,mem,h,fun he => absurd he havePref⟩
    obtain ⟨a,mem,ha,prefer⟩ := head
    refine ⟨a::xs,⟨mem,rep⟩,?_,?_⟩
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | old
      · exact ha
      · exact ok b old
    · intro i e hit choose
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hit
        subst e
        exact congrArg some (prefer choose)
      | succ i => exact selected i e hit choose

/-- A product fails exactly when each individual domain contains
a compatible choice. -/
private theorem may_fail_iff (ds : Domains) :
    (ds.all fun d => d.any (allowed (roots ds))) = true ↔
      ∃ xs, Represents ds xs ∧ xs.all (Frontier.fixed xs) = true := by
  simp only [List.all_eq_true,List.any_eq_true]
  constructor
  · intro possible
    obtain ⟨xs,rep,ok,selected⟩ :=
      selectArcs (allowed (roots ds)) (fun i => some (i,false)) possible
        (fun _ d hit h => allowed_iff.mpr ⟨d,hit,h⟩)
    refine ⟨xs,rep,?_⟩
    rintro (_ | ⟨i,s⟩) mem
    · rfl
    obtain ⟨d,hit,h⟩ := allowed_iff.mp (ok _ mem)
    exact decide_eq_true (selected i d hit h)
  · rintro ⟨xs,rep,fixed⟩ d member
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp member
    obtain ⟨a,atI,ha⟩ := rep.atSlot hit
    refine ⟨a,ha,?_⟩
    rcases a with _ | ⟨k,s⟩
    · rfl
    have weak : xs[k]? = some (some (k,false)) :=
      of_decide_eq_true (fixed _ (List.mem_of_getElem? atI))
    exact allowed_iff.mpr (rep.lookup weak)

/-- The empty product represents the zero-slot graph. An empty
domain anywhere in a product means it has no realizations. -/
def safe (ds : Domains) : Bool :=
  let marks := roots ds
  !(ds.all fun d => d.any (allowed marks))

theorem safe_iff (ds : Domains) :
    safe ds = true ↔ ∀ xs, Represents ds xs → xs.all (Frontier.fixed xs) ≠ true := by
  simp only [safe,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,may_fail_iff,not_exists,not_and]

#print axioms safe_iff
end Risp.HandlerGroup.SizeChange.Symbolic
