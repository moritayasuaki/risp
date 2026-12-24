import Std

/-!
The infinite Ramsey argument used in the size-change proof.
An unbounded set of indices supplies an infinite subsequence on which
each index sees just one color on all later edges. One of these colors
occurs unboundedly often. All choices are confined to the proof.
-/
namespace Risp.HandlerGroup.SizeChange

private def Unbounded (s : Nat → Prop) := ∀ i, ∃ j, i < j ∧ s j

private theorem unbounded_all : Unbounded (fun _ => True) :=
  fun i => ⟨i+1, Nat.lt_succ_self _, trivial⟩

private theorem Unbounded.after {s : Nat → Prop} (h : Unbounded s) (k : Nat) :
    Unbounded (fun j => k < j ∧ s j) := by
  intro i
  obtain ⟨j, lt, mem⟩ := h (max i k)
  exact ⟨j, by omega, by omega, mem⟩

private theorem pigeonhole {α : Type} (palette : List α) (g : Nat → α)
    {s : Nat → Prop} (h : Unbounded s) (mem : ∀ i, s i → g i ∈ palette) :
    ∃ c ∈ palette, Unbounded (fun i => s i ∧ g i = c) := by
  induction palette generalizing s with
  | nil =>
    obtain ⟨j, _, hj⟩ := h 0
    exact absurd (mem j hj) (List.not_mem_nil)
  | cons c cs ih =>
    by_cases often : Unbounded (fun i => s i ∧ g i = c)
    · exact ⟨c, .head _, often⟩
    obtain ⟨k, bound⟩ := Classical.not_forall.mp often
    have rest : ∀ j, k < j ∧ s j → g j ∈ cs := by
      rintro j ⟨lt,hj⟩
      exact (List.mem_cons.mp (mem j hj)).resolve_left fun eq => bound ⟨j, lt, hj, eq⟩
    obtain ⟨d, hd, many⟩ := ih (h.after k) rest
    refine ⟨d, .tail _ hd, fun i => ?_⟩
    obtain ⟨j, lt, ⟨_, hj⟩, eq⟩ := many i
    exact ⟨j, lt, hj, eq⟩

private theorem Unbounded.subsequence {s : Nat → Prop} (h : Unbounded s) :
    ∃ f : Nat → Nat, (∀ i j, i < j → f i < f j) ∧ ∀ i, s (f i) := by
  let f : Nat → Nat := Nat.rec (motive := fun _ => Nat)
    (h 0).choose (fun _ n => (h n).choose)
  have step (i : Nat) : f i < f (i+1) ∧ s (f (i+1)) := (h (f i)).choose_spec
  refine ⟨f, ?_, ?_⟩
  · intro i j lt
    change i+1 ≤ j at lt
    induction lt with
    | refl => exact (step i).1
    | step _ ih => exact Nat.lt_trans ih (step _).1
  · intro i
    cases i with
    | zero => exact (h 0).choose_spec.2
    | succ i => exact (step i).2

/-- Every finite coloring of ordered pairs has an infinite increasing
subsequence all of whose forward pairs have the same color. -/
theorem ramsey {α : Type} (palette : List α) (color : Nat → Nat → α)
    (mem : ∀ i j, i < j → color i j ∈ palette) :
    ∃ (c : α) (f : Nat → Nat), (∀ i j, i < j → f i < f j) ∧
      ∀ i j, i < j → color (f i) (f j) = c := by
  let Pool := {s : Nat → Prop // Unbounded s}
  let pick (s : Pool) := (s.property 0).choose
  have picked (s : Pool) : s.val (pick s) := (s.property 0).choose_spec.2
  -- After selecting an index, keep only a single unbounded color class.
  have many (s : Pool) : ∃ c ∈ palette,
      Unbounded (fun j => (pick s < j ∧ s.val j) ∧ color (pick s) j = c) :=
    pigeonhole palette (color (pick s)) (s.property.after (pick s))
      (fun j hj => mem _ j hj.1)
  let pools : Nat → Pool := Nat.rec (motive := fun _ => Pool)
    ⟨_, unbounded_all⟩ (fun _ s => ⟨_, (many s).choose_spec.2⟩)
  have nested (i j : Nat) (le : i ≤ j) (x : Nat) : (pools j).val x → (pools i).val x := by
    induction le with
    | refl => exact id
    | step _ ih => exact fun hx => ih hx.1.2
  let row (i : Nat) := (many (pools i)).choose
  have edge (i j : Nat) (lt : i < j) :
      pick (pools i) < pick (pools j) ∧ color (pick (pools i)) (pick (pools j)) = row i := by
    have hx := nested (i+1) j lt _ (picked (pools j))
    exact ⟨hx.1.1, hx.2⟩
  obtain ⟨c, _, hc⟩ := pigeonhole palette row unbounded_all
    (fun i _ => (many (pools i)).choose_spec.1)
  obtain ⟨f, inc, fixed⟩ := hc.subsequence
  exact ⟨c, fun i => pick (pools (f i)), fun i j lt => (edge _ _ (inc i j lt)).1,
    fun i j lt => (edge _ _ (inc i j lt)).2.trans (fixed i).2⟩

/-- If a value were inaccessible, it would have an inaccessible
predecessor. Iterating that choice would yield an infinite chain. -/
theorem wf_of_no_chain {α : Type} (r : α → α → Prop)
    (h : ∀ f : Nat → α, (∀ i, r (f (i+1)) (f i)) → False) : WellFounded r := by
  refine ⟨fun a => Classical.byContradiction fun bad => ?_⟩
  let Bad := {x : α // ¬ Acc r x}
  have desc (x : Bad) : ∃ y : Bad, r y.val x.val := by
    apply Classical.byContradiction
    intro no
    apply x.property
    exact .intro _ fun y edge => Classical.byContradiction fun hy => no ⟨⟨y,hy⟩,edge⟩
  let chain : Nat → Bad := Nat.rec (motive := fun _ => Bad)
    ⟨a,bad⟩ (fun _ x => (desc x).choose)
  exact h (fun i => (chain i).val) (fun i => (desc (chain i)).choose_spec)

#print axioms ramsey
#print axioms wf_of_no_chain
end Risp.HandlerGroup.SizeChange
