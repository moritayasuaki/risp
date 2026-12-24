import HandlerRamsey
import HandlerSCTGraph

/-!
The size-change principle for finite, composition-closed sets of
graphs. Composing path segments preserves what they say about actual
arguments. An infinite path would have an infinite subsequence whose
segments all have the same graph. This graph is idempotent, and
therefore has a strict diagonal if the check succeeded.
-/
namespace Risp.HandlerGroup.SizeChange

private theorem follow_map (xs ys : List Arc) (z : Arc) :
    follow (ys.map (follow xs)) z = follow xs (follow ys z) := by
  rcases z with _ | ⟨i,b⟩
  · rfl
  simp only [follow, List.getElem?_map]
  cases ys[i]? with
  | none => rfl
  | some a =>
    rcases a with _ | ⟨j,c⟩
    · rfl
    simp only [Option.map_some, follow]
    cases xs[j]? with
    | none => rfl
    | some d =>
      rcases d with _ | ⟨k,u⟩
      · rfl
      simp [Bool.or_assoc]

theorem compose_assoc (a b c : Graph) :
    compose (compose a b) c = compose a (compose b c) := by
  simp [compose, List.map_map, Function.comp_def, funext (follow_map a.arcs b.arcs)]

def passes (g : Graph) : Bool :=
  if g.src = g.dst ∧ compose g g = g then
    (List.range g.arcs.length).any fun k => decide (g.arcs[k]? = some (some (k,true)))
  else true

variable {α : Type} {name : α → String} {size : α → Nat → Nat}

structure Fits (name : α → String) (size : α → Nat → Nat) (g : Graph) (x y : α) : Prop where
  src : g.src = name x
  dst : g.dst = name y
  arc : ∀ j k (b : Bool), g.arcs[j]? = some (some (k,b)) →
    if b then size y j < size x k else size y j ≤ size x k

theorem Fits.trans {a b : Graph} {x y z : α}
    (left : Fits name size a x y) (right : Fits name size b y z) :
    Fits name size (compose a b) x z := by
  refine ⟨left.src, right.dst, ?_⟩
  intro j k strict hit
  simp only [compose, List.getElem?_map, Option.map_eq_some_iff] at hit
  rcases hit with ⟨_ | ⟨l,u⟩,toJ,eq⟩
  · contradiction
  rw [follow] at eq
  split at eq
  · rename_i i v toL
    cases eq
    have ab := left.arc l k v toL
    have bc := right.arc j l u toJ
    cases u <;> cases v <;> simp at ab bc ⊢ <;> omega
  · contradiction

def Step (name : α → String) (size : α → Nat → Nat) (gs : List Graph) (y x : α) : Prop :=
  ∃ g ∈ gs, Fits name size g x y

/-- The well-founded compiler tests the relation on actual values.
Only arcs present in the graph impose a runtime comparison. -/
private def fits (name : α → String) (size : α → Nat → Nat) (g : Graph) (x y : α) : Bool :=
  decide (g.src = name x ∧ g.dst = name y) &&
    (List.range g.arcs.length).all fun j =>
      match g.arcs[j]? with
      | some (some (k,b)) => decide (if b then size y j < size x k else size y j ≤ size x k)
      | _ => true

private theorem fits_iff {g : Graph} {x y : α} :
    fits name size g x y = true ↔ Fits name size g x y := by
  simp only [fits,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨⟨src,dst⟩,pass⟩
    refine ⟨src,dst,fun j k b hit => ?_⟩
    have test := pass j (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hit).choose)
    rw [hit] at test
    exact of_decide_eq_true test
  · intro h
    refine ⟨⟨h.src,h.dst⟩,fun j _ => ?_⟩
    split
    · rename_i k b hit
      exact decide_eq_true (h.arc j k b hit)
    · rfl

instance (name : α → String) (size : α → Nat → Nat) (gs : List Graph) :
    DecidableRel (Step name size gs) := fun y x =>
  decidable_of_iff ((gs.any fun g => fits name size g x y) = true)
    (by simp only [List.any_eq_true,fits_iff,Step])

def Closed (gs : List Graph) : Prop :=
  ∀ {a b : Graph}, a ∈ gs → b ∈ gs → a.dst = b.src → compose a b ∈ gs

/-- A nonempty segment of length d+1, starting at i. -/
private def segment (e : Nat → Graph) (i : Nat) : Nat → Graph
  | 0 => e i
  | d+1 => compose (e i) (segment e (i+1) d)

private theorem split_segment (e : Nat → Graph) (i a b : Nat) :
    segment e i (a+1+b) = compose (segment e i a) (segment e (i+a+1) b) := by
  induction a generalizing i with
  | zero => simp [Nat.add_comm 1 b,segment]
  | succ a ih =>
    rw [show a+1+1+b = (a+1+b)+1 by omega, segment, ih, segment, compose_assoc]
    rw [show i+1+a+1 = i+(a+1)+1 by omega]

private def path (e : Nat → Graph) (i j : Nat) := segment e i (j-i-1)

private theorem join_path (e : Nat → Graph) (i j k : Nat) (ij : i < j) (jk : j < k) :
    path e i k = compose (path e i j) (path e j k) := by
  have h := split_segment e i (j-i-1) (k-j-1)
  rw [show j-i-1+1+(k-j-1) = k-i-1 by omega, show i+(j-i-1)+1 = j by omega] at h
  exact h

private theorem path_fits {gs : List Graph} (closed : Closed gs)
    (e : Nat → Graph) (f : Nat → α)
    (ok : ∀ i, e i ∈ gs ∧ Fits name size (e i) (f i) (f (i+1)))
    (i j : Nat) (lt : i < j) :
    path e i j ∈ gs ∧ Fits name size (path e i j) (f i) (f j) := by
  change i+1 ≤ j at lt
  induction lt with
  | refl => simpa [path, segment] using ok i
  | @step j prior ih =>
    rw [join_path e i j (j+1) prior (Nat.lt_succ_self _)]
    have last : path e j (j+1) = e j := by simp [path, segment]
    rw [last]
    exact ⟨closed ih.1 (ok j).1 (ih.2.dst.trans (ok j).2.src.symm), ih.2.trans (ok j).2⟩

/-- An idempotent segment repeats the same changes each time around
the cycle. Its strict diagonal gives an infinite descent in Nat. -/
theorem step_wf {gs : List Graph} (closed : Closed gs) (test : gs.all passes = true) :
    WellFounded (Step name size gs) := by
  apply wf_of_no_chain
  intro f step
  let e := fun i => (step i).choose
  have ok := path_fits closed e f (name := name) (size := size) fun i => (step i).choose_spec
  obtain ⟨g,p,inc,mono⟩ := ramsey gs (path e) (fun i j lt => (ok i j lt).1)
  have onPath (i : Nat) : g ∈ gs ∧ Fits name size g (f (p i)) (f (p (i+1))) := by
    rw [← mono i (i+1) (Nat.lt_succ_self i)]
    exact ok _ _ (inc _ _ (Nat.lt_succ_self _))
  have loop : g.src = g.dst := (onPath 1).2.src.trans (onPath 0).2.dst.symm
  have idem := join_path e _ _ _ (inc 0 1 (by decide)) (inc 1 2 (by decide))
  rw [mono 0 2 (by decide),mono 0 1 (by decide),mono 1 2 (by decide)] at idem
  have passed := List.all_eq_true.mp test g (onPath 0).1
  rw [passes, if_pos ⟨loop,idem.symm⟩] at passed
  obtain ⟨k,_,arc⟩ := List.any_eq_true.mp passed
  let value := fun i => size (f (p i)) k
  have less (i : Nat) : value (i+1) < value i :=
    (onPath i).2.arc k k true (of_decide_eq_true arc)
  have bound (i : Nat) : i + value i ≤ value 0 := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := less i
      omega
  have := bound (value 0 + 1)
  omega

#print axioms step_wf
end Risp.HandlerGroup.SizeChange
