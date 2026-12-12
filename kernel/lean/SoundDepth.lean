import SoundEval

/-! Increasing the call depth can resolve a timeout, but cannot change
a completed result. This property also holds for unchecked programs. -/
namespace Risp.Core.Sound

inductive Refines : Result α → Result α → Prop where
  | timeout : Refines .timeout y
  | same : Refines x x

private theorem Refines.thenDo {x y : Result α} {f g : α → Result β}
    (h : Refines x y) (next : ∀ a, Refines (f a) (g a)) :
    Refines (x.thenDo f) (y.thenDo g) := by
  cases h with
  | timeout => exact .timeout
  | same => cases x <;> first | exact .same | exact next _

private theorem Refines.leave (h : Refines x y) : Refines (leave x) (leave y) :=
  h.thenDo fun _ => .same

private def CallsRefine (f g : Dispatch) := ∀ key vs, Refines (f key vs) (g key vs)
private def CodesRefine (c d : Code) := ∀ s, Refines (c s) (d s)

private inductive KidsRefine : List Code → List Code → Prop where
  | nil : KidsRefine [] []
  | cons : CodesRefine c d → KidsRefine cs ds → KidsRefine (c::cs) (d::ds)

private theorem arguments_refine (kids : KidsRefine cs ds) (s : Store) :
    Refines (arguments cs s) (arguments ds s) := by
  induction kids generalizing s with
  | nil => exact .same
  | cons head _ ih =>
    apply Refines.thenDo (head s)
    exact fun x => (ih x.2).thenDo fun _ => .same

private theorem applyArgs_refine (kids : KidsRefine cs ds) (step : ∀ vs, Refines (f vs) (g vs)) :
    CodesRefine (applyArgs cs f) (applyArgs ds g) :=
  fun s => (arguments_refine kids s).thenDo fun xs => (step xs.1).thenDo fun _ => .same

private theorem inspect_refine (kids : KidsRefine cs ds) :
    Refines (inspect p shared cs v s) (inspect p shared ds v s) := by
  cases kids <;> try exact .same
  rename_i z rest
  cases rest <;> try exact .same
  rename_i b rest
  cases rest <;> try exact .same
  rename_i n rest
  cases rest <;> try exact .same
  rename_i a rest
  cases rest <;> try exact .same
  rename_i c rest
  cases rest <;> try exact .same
  cases v <;> try exact .same
  case datum d =>
    cases d with
    | nil => exact z _
    | bool => exact (b _).leave
    | num => exact (n _).leave
    | sym => exact (a _).leave
    | cons => exact (c _).leave.leave

private theorem perform_refine (calls : CallsRefine f g) (kids : KidsRefine cs ds) :
    CodesRefine (perform m f sub op cs) (perform m g sub op ds) := by
  cases op with
  | literal | owner | load | share | reborrow | touch | pointer =>
    intro s
    cases kids <;> exact .same
  | prim => exact applyArgs_refine kids fun _ => .same
  | call => exact applyArgs_refine kids (calls _)
  | invoke =>
    apply applyArgs_refine kids
    intro vs
    cases vs with
    | nil => exact .same
    | cons v vs => cases v <;> first | exact .same | exact calls _ _
  | branch =>
    intro s
    cases kids <;> try exact .same
    rename_i cond rest
    cases rest <;> try exact .same
    rename_i yes rest
    cases rest <;> try exact .same
    rename_i no rest
    cases rest <;> try exact .same
    apply Refines.thenDo (cond s)
    rintro ⟨v,st⟩
    cases v <;> try exact .same
    case boolean b => cases b
                      · exact no st
                      · exact yes st
  | bind | sequence =>
    intro s
    cases kids <;> try exact .same
    rename_i first rest
    cases rest <;> try exact .same
    rename_i next rest
    cases rest <;> try exact .same
    apply Refines.thenDo (first s)
    rintro ⟨v,st⟩
    first
    | exact (next _).leave
    | cases v <;> first | exact .same | exact next st
  | borrow i u p via t =>
    intro s
    cases kids with
    | nil => cases via <;> exact .same
    | cons body rest =>
      cases rest with
      | cons => cases via <;> exact .same
      | nil =>
        cases via with
        | none => exact (body _).leave
        | some name =>
          simp only [perform]
          cases m.program.views name
          · exact .same
          · exact (body _).leave
  | block | drop | setRoot | replace | write =>
    intro s
    cases kids <;> try exact .same
    rename_i body rest
    cases rest <;> try exact .same
    first
    | exact body s
    | exact (body s).thenDo fun _ => .same
  | inspect p handle t =>
    intro s
    cases handle with
    | some i =>
      simp only [perform]
      exact Refines.thenDo .same fun _ => inspect_refine kids
    | none =>
      cases kids with
      | nil => exact .same
      | cons scrut arms => exact (scrut s).thenDo fun _ => inspect_refine arms

mutual
private theorem eval_refine (calls : CallsRefine f g) (t : Term) :
    CodesRefine (eval m f sub t) (eval m g sub t) := by
  cases t with
  | node _ _ children => exact perform_refine calls (children_refine calls children)
private theorem children_refine (calls : CallsRefine f g) (ts : Forest) :
    KidsRefine (evalChildren m f sub ts) (evalChildren m g sub ts) := by
  cases ts with
  | nil => exact .nil
  | cons t ts => exact .cons (eval_refine calls t) (children_refine calls ts)
end

theorem run_refines (m : Module) (more : n ≤ k) :
    ∀ key args, Refines (run m n key args) (run m k key args) := by
  induction n generalizing k with
  | zero => exact fun _ _ => .timeout
  | succ n ih =>
    cases k with
    | zero => contradiction
    | succ k =>
      intro key args
      simp only [run,dispatch]
      split
      · exact .same
      · apply Refines.thenDo
        · exact eval_refine (ih (Nat.le_of_succ_le_succ more)) _ _
        · exact fun _ => .same

theorem Refines.stable (h : Refines x y) (done : x ≠ .timeout) : y = x := by
  cases h with
  | timeout => contradiction
  | same => rfl

theorem run_stable (m : Module) (more : n ≤ k) (done : run m n key args = .ok v) :
    run m k key args = .ok v := by
  have h := run_refines m more key args
  rw [done] at h
  exact h.stable (by simp)

theorem run_fault_stable (m : Module) (more : n ≤ k) (done : run m n key args = .fault) :
    run m k key args = .fault := by
  have h := run_refines m more key args
  rw [done] at h
  exact h.stable (by simp)

#print axioms run_stable
#print axioms run_fault_stable
end Risp.Core.Sound
