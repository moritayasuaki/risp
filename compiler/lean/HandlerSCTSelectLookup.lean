import HandlerSCTSelectSyntax
import HandlerSCTSelectNumbers

/-! Scans, indexed reads and stable equality in the wire algebra. -/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Machine
open SingleTime

variable {I J : Type} {x y z : I → Bits}

variable {α β γ : Type} [Wire α] [Wire β] [Wire γ]
  {f g : I → List α} {init : I → β}

variable {n : I → Nat}

theorem bits_sub {u v : List α} (h : u.Sublist v) : (bits u).length ≤ (bits v).length := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => simp; omega
  | cons_cons _ _ ih => simp; omega

theorem Build.drop (a : Build x f) (m : Build x n) :
    Build x (fun i => (f i).drop (n i)) := by
  have iter (k : Nat) (s : List α) : iterate List.tail k s = s.drop k := by
    induction k generalizing s with
    | zero => simp [iterate]
    | succ k ih =>
      rw [iterate,ih]
      cases s <;> simp
  refine (a.iter m List.tail (Build.read (fun z : List α => z)).tl .arg ?_).eq (fun _ => iter ..)
  intro i j _
  rw [iter]
  have := bits_sub (List.drop_sublist j (f i))
  simp only [Poly.atN,bits_pair,frame_length]; omega

theorem Build.take (a : Build x f) (m : Build x n) :
    Build x (fun i => (f i).take (n i)) := by
  apply (a.reverse.drop (a.length.sub m)).reverse.eq
  intro i
  rw [List.drop_reverse,List.reverse_reverse]
  by_cases h : n i ≤ (f i).length
  · rw [Nat.sub_sub_self h]
  simp [Nat.sub_eq_zero_of_le (Nat.le_of_not_ge h),List.take_of_length_le (Nat.le_of_not_ge h)]

theorem Build.head? (a : Build x f) : Build x (fun i => (f i).head?) := by
  have h := a.map (u := Option.some) (Build.read (fun i : α => i)).some
  exact (h.hd none).eq fun i => by cases f i <;> rfl

theorem Build.get? (a : Build x f) (m : Build x n) :
    Build x (fun i => (f i)[n i]?) :=
  (a.drop m).head?.eq fun _ => List.head?_drop

theorem Build.min {u : I → Nat} (a : Build x n) (b : Build x u) :
    Build x (fun i => min (n i) (u i)) :=
  ((a.le b).cond a b).eq fun i => by simp [Nat.min_def]


theorem Build.indexed (l : Build x f) {p : I → α → Bool} (b : Mapper x f p) :
    Build x (fun i => (f i).find? (p i)) := by
  apply (l.filterEach b).head?.eq
  intro i
  induction f i with
  | nil => rfl
  | cons a t ih =>
    rw [List.find?_cons,List.filter_cons]
    cases e : p i a <;> simp [ih]

theorem Build.flatMapEach (l : Build x f) {p : I → α → List β} (b : Mapper x f p) :
    Build x (fun i => (f i).flatMap (p i)) := by
  apply (l.mapEach b).flat.eq
  intro i
  induction f i with
  | nil => rfl
  | cons a t ih => simp [ih]

theorem Build.zip [Inhabited α] [Inhabited β] {r : I → List β} (l : Build x f) (u : Build x r) :
    Build x (fun i => (f i).zip (r i)) := by
  let len := fun i => Nat.min (f i).length (r i).length
  let js := fun i => List.range (len i)
  have clock : Build x js := (l.length.min u.length).range
  let get := fun i (j : Nat) => ((f i)[j]?.getD default,(r i)[j]?.getD default)
  have index := mapperEl x js
  have a := ((l.outer js).get? index).getD (Build.const _ default)
  have b := ((u.outer js).get? index).getD (Build.const _ default)
  apply (clock.mapEach (g := get) (a.pair b)).eq
  intro i
  apply List.ext_getElem
  · simp [js,len]
  intro k h m
  simp only [List.length_zip,Nat.lt_min] at m
  simp [js,get,List.getElem?_eq_getElem m.1,List.getElem?_eq_getElem m.2]


theorem Build.compare {a b : I → α} (u : Build x a) (v : Build x b) :
    Build x (fun i => bits (a i) == bits (b i)) := u.raw.equal v.raw

theorem Build.eqb [ExactWire α] [BEq α] [LawfulBEq α] {a b : I → α}
    (u : Build x a) (v : Build x b) : Build x (fun i => a i == b i) := by
  apply (u.compare v).eq
  intro i
  rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
  exact ⟨ExactWire.unique _ _,congrArg bits⟩

theorem Build.contains [ExactWire α] [BEq α] [LawfulBEq α] {t : I → α}
    (l : Build x f) (a : Build x t) : Build x (fun i => (f i).contains (t i)) := by
  apply (l.anyEach (p := fun i v => v == t i) ((mapperEl x f).eqb (a.outer f))).eq
  intro i
  rw [Bool.eq_iff_iff]; simp [List.any_eq_true]

def removeCopies [Wire α] (b : List α) (a : α) :=
  if b.any (fun d => bits d == bits a) then b else b ++ [a]

theorem Build.removeCopies (l : Build x f) :
    Build x (fun i => (f i).foldl Machine.removeCopies []) := by
  let op := fun (_ : I) (b : List α) (a : α) => Machine.removeCopies b a
  have init := Build.const x ([] : List α)
  have lim := accum l init op (((Small.const x 2).mul l.size).add (Small.const x 1)) (by
    intro i b v m
    have := bits_mem m
    simp only [op,Machine.removeCopies]
    split <;> simp [bits_append] <;> omega)
  refine l.foldl init op ?_ lim
  let u (j : (I × List α) × α) := j.1.2
  let v (j : (I × List α) × α) := j.2
  let env (j : (I × List α) × α) := frame (x j.1.1) (bits (u j,v j))
  have h : Build env (fun j => (u j,v j)) :=
    Build.extra (y := fun j : (I × List α) × α => x j.1.1) (Build.read _)
  have test := h.fst.anyEach (p := fun j d => bits d == bits (v j))
    ((mapperEl env u).compare (h.snd.outer u))
  exact test.cond h.fst (h.fst.append (h.snd.cons (Build.const _ [])))


theorem removed [BEq α] [LawfulBEq α] (u : List α)
    (inj : ∀ a ∈ u, ∀ b ∈ u, bits a = bits b → a = b) :
    u.foldl removeCopies [] = u.eraseDups := by
  have one (a : α) (v : List α) : [a].removeAll v = if a ∈ v then [] else [a] := by
    induction v with
    | nil => simp
    | cons b bs ih =>
      rw [List.removeAll_cons]
      by_cases e : a = b
      · simp [e]
      simp [e,ih]
  suffices ∀ v : List α, v.reverse ⊆ u →
      v.reverse.foldl removeCopies [] = v.reverse.eraseDups from
    by simpa using this u.reverse (by simp)
  intro v
  induction v with
  | nil => intro; rfl
  | cons a v ih =>
    rw [List.reverse_cons]
    intro incl
    have sub : v.reverse ⊆ u := fun _ m => incl (List.mem_append_left _ m)
    have ma := incl (List.mem_append_right _ List.mem_cons_self)
    have e : (v.reverse.eraseDups.any fun b => bits b == bits a) = true ↔ a ∈ v.reverse := by
      simp only [List.any_eq_true,beq_iff_eq,List.mem_eraseDups]
      constructor
      · rintro ⟨b,mb,h⟩
        rwa [← inj b (sub mb) a ma h]
      exact fun mem => ⟨a,mem,rfl⟩
    rw [List.foldl_append,ih sub,List.foldl_cons,List.foldl_nil,removeCopies,
      List.eraseDups_append,one]
    by_cases mem : a ∈ v.reverse <;> simp [e,mem,List.eraseDups_cons]

theorem Build.eraseDups [ExactWire α] [BEq α] [LawfulBEq α] (a : Build x f) :
    Build x (fun i => (f i).eraseDups) :=
  a.removeCopies.eq fun _ => removed _ (fun _ _ _ _ => ExactWire.unique _ _)


theorem Build.indexBy [BEq α] [LawfulBEq α] {t : I → α}
    (l : Build x f) (a : Build x t) (inj : ∀ i b, b ∈ f i → bits b = bits (t i) → b = t i) :
    Build x (fun i => (f i).idxOf (t i)) := by
  let step (i : I) (n : Nat) (b : α) := if bits b == bits (t i) then 0 else n+1
  have init := Build.const x (0 : Nat)
  have lim := accum l.reverse init step (Small.const x 1)
    (by intro i b u _; simp [step]; split <;> omega)
  refine (l.reverse.foldl init step ?_ lim).eq ?_
  · have h := Build.extra (y := fun j : (I × Nat) × α => x j.1.1)
      (Build.read fun j => (j.1.2,j.2))
    have u := (a.reindex (fun j : (I × Nat) × α => j.1.1)).keep (fun j => bits (j.1.2,j.2))
    exact (h.snd.compare u).cond (Build.const _ 0) (h.fst.add (Build.const _ 1))
  intro i
  suffices ∀ v : List α, v ⊆ f i → v.reverse.foldl (step i) 0 = v.idxOf (t i) from
    this _ (fun _ m => m)
  intro v
  induction v with
  | nil => intro; rfl
  | cons b v ih =>
    intro sub
    obtain ⟨m,rest⟩ := List.cons_subset.mp sub
    have e : (bits b == bits (t i)) = (b == t i) := by
      rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
      exact ⟨inj i b m,congrArg bits⟩
    rw [List.reverse_cons,List.foldl_append,ih rest,List.foldl_cons,List.foldl_nil]
    simp only [step,e,List.idxOf_cons]
    cases b == t i <;> rfl

theorem Build.indexOf [ExactWire α] [BEq α] [LawfulBEq α] {t : I → α}
    (l : Build x f) (a : Build x t) : Build x (fun i => (f i).idxOf (t i)) :=
  l.indexBy a fun _ _ _ => ExactWire.unique _ _

end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Machine
