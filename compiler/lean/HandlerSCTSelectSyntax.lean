import HandlerSCTSelectLists

/-! Branching and list operations compiled to bit-stack programs. -/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Machine
open SingleTime

variable {I J : Type} {x y z : I → Bits}

variable {α β γ : Type} [Wire α] [Wire β] [Wire γ]
  {f g : I → List α} {init : I → β}

variable {u v : I → Bool} {o : I → Option α}

theorem Build.not (a : Build x u) : Build x (fun i => !u i) :=
  (a.cond (Build.const _ false) (Build.const _ true)).eq fun i => by cases u i <;> rfl

theorem Build.and (a : Build x u) (b : Build x v) : Build x (fun i => u i && v i) :=
  (a.cond b (Build.const _ false)).eq fun i => by cases u i <;> rfl

theorem Build.or (a : Build x u) (b : Build x v) : Build x (fun i => u i || v i) :=
  (a.cond (Build.const _ true) b).eq fun i => by cases u i <;> rfl

theorem Build.xor (a : Build x u) (b : Build x v) : Build x (fun i => Bool.xor (u i) (v i)) :=
  (a.cond b.not b).eq fun i => by cases u i <;> cases v i <;> rfl

theorem Build.some {y : I → α} (a : Build x y) : Build x (fun i => Option.some (y i)) :=
  a.raw.push true

theorem Build.isSome (a : Build x o) : Build x (fun i => (o i).isSome) := by
  have t : Build x (fun i => (bits (o i)).isEmpty) := a.raw.empty
  exact t.not.eq fun i => by cases o i <;> rfl

theorem Build.getD {d : I → α} (a : Build x o) (b : Build x d) :
    Build x (fun i => (o i).getD (d i)) := by
  apply Build.branch a.isSome
  · exact (a.raw.reindex Subtype.val).pop.eq fun j => by
      dsimp only
      have m := j.property
      cases e : o j.val <;> first | rfl | simp [e] at m
  exact (b.reindex Subtype.val).eq fun j => by
    have m := j.property
    cases e : o j.val <;> first | rfl | simp [e] at m

theorem Build.opt [Inhabited α] (a : Build x o) {r : α → β} (b : Fast r) :
    Build x (fun i => (o i).map r) :=
  (a.isSome.cond ((a.getD (Build.const _ default)).mapFn b).some
    (Build.const _ none)).eq fun i => by cases o i <;> rfl


theorem Build.filterEach (l : Build x f) {p : I → α → Bool} (b : Mapper x f p) :
    Build x (fun i => (f i).filter (p i)) := by
  let step := fun i t => if p i t then [t] else []
  have v : Build (fun j : Member f => frame (x j.val.1) (bits j.val.2)) (fun j => j.val.2) :=
    (Build.read _).extra
  have m : Mapper x f step := Build.cond b (v.cons (Build.const _ [])) (Build.const _ [])
  apply (l.mapEach (g := step) m).flat.eq
  intro i
  induction f i with
  | nil => rfl
  | cons a t ih =>
    rw [List.map_cons,List.flatten_cons,ih]
    cases h : p i a <;> simp [step,h]

theorem Build.countEach (l : Build x f) {p : I → α → Bool} (b : Mapper x f p) :
    Build x (fun i => (f i).countP (p i)) :=
  (l.filterEach b).length.eq fun _ => (List.countP_eq_length_filter ..).symm

theorem Build.anyEach (l : Build x f) {p : I → α → Bool} (b : Mapper x f p) :
    Build x (fun i => (f i).any (p i)) := by
  apply (l.filterEach b).isEmpty.not.eq
  intro i
  induction f i with
  | nil => rfl
  | cons a t ih =>
    cases h : p i a <;> simp only [List.filter_cons,List.any_cons,h] <;> simp_all

theorem Build.allEach (l : Build x f) {p : I → α → Bool} (b : Mapper x f p) :
    Build x (fun i => (f i).all (p i)) := by
  apply (l.anyEach (p := fun i a => !p i a) (Build.not b)).not.eq
  intro i
  induction f i with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem mapperEl (x : I → Bits) (f : I → List α) :
    Mapper x f (fun _ a => a) := (Build.read _).extra

theorem Build.outer (a : Build x init) (f : I → List α) :
    Mapper x f (fun i _ => init i) := (a.reindex (fun j : Member f => j.val.1)).keep _


class ExactWire (α : Type) [Wire α] : Prop where
  unique : ∀ a b : α, bits a = bits b → a = b

theorem frame_inj {a b c d : Bits} (eq : frame a b = frame c d) : a = c ∧ b = d := by
  induction a generalizing c with
  | nil => cases c <;> simp [frame] at *; exact eq
  | cons x xs ih =>
    cases c with
    | nil => simp [frame] at eq
    | cons y ys =>
      simp only [frame,List.cons.injEq] at eq
      obtain ⟨rfl,t⟩ := ih eq.2.2
      exact ⟨congrArg (· :: xs) eq.2.1,t⟩

instance : ExactWire Bool := ⟨by intro a b h; simpa using h⟩
instance : ExactWire Nat := ⟨by intro a b e; simpa using congrArg List.length e⟩
instance [ExactWire α] [ExactWire β] : ExactWire (α × β) := by
  constructor
  rintro ⟨a,b⟩ ⟨u,v⟩ h
  rw [bits_pair,bits_pair] at h
  have t := frame_inj h
  exact Prod.ext (ExactWire.unique _ _ t.1) (ExactWire.unique _ _ t.2)

instance [ExactWire α] : ExactWire (List α) := by
  constructor
  intro l
  induction l with
  | nil =>
    intro u
    cases u with
    | nil => simp
    | cons a t => simp; cases bits a <;> simp [frame]
  | cons a t ih =>
    intro u
    cases u with
    | nil => simp; cases bits a <;> simp [frame]
    | cons b r =>
      intro e
      rw [bits_cons,bits_cons] at e
      have p := frame_inj e
      rw [ExactWire.unique _ _ p.1,ih _ p.2]

instance [ExactWire α] : ExactWire (Option α) where
  unique a b h := by
    cases a <;> cases b <;> first | rfl | contradiction | skip
    exact congrArg some (ExactWire.unique _ _ (List.cons.inj h).2)

end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Machine
