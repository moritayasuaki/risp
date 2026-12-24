import HandlerCompressionSize

/-! Both recompression passes expose ends of variable values, then
process each stretch of explicit letters. A surviving variable always
separates its two neighboring stretches. -/
namespace Risp.HandlerGroup.Recompress

def change (T : Seq → Seq) (s : System) : System :=
  s.map (fun e => (T e.1, T e.2))

@[simp] theorem sides_change (T : Seq → Seq) (s : System) :
    sides (change T s) = (sides s).map T := by
  induction s <;> simp_all [change, sides]

@[simp] theorem sides_length (s : System) : (sides s).length = 2 * s.length := by
  induction s <;> simp_all [sides] <;> omega

theorem sum_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem bounded_mem {α : Type} {a : α} {xs : List α} (f : α → Nat) (h : a ∈ xs) :
    f a ≤ (xs.map f).sum := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp h with rfl | m
    · omega
    · exact Nat.le_trans (ih m) (Nat.le_add_left ..)

theorem flat_size {α β : Type} (f : α → List β) (n : Nat) (size : ∀ a, (f a).length ≤ n)
    (xs : List α) : (xs.flatMap f).length ≤ n * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add, Nat.mul_one]
    have := size x
    omega

@[simp] theorem eval_append (f : Valuation) (x y : Seq) :
    eval f (x ++ y) = eval f x ++ eval f y := by simp [eval]

@[simp] theorem eval_map (f : Valuation) (u : List Nat) :
    eval f (u.map .lit) = u := by induction u <;> simp_all [eval,expand]

structure Plan (α : Type) where
  letter : Nat → α
  lo : Nat → List α
  hi : Nat → List α
  live : Nat → Bool
  size : ∀ i, (lo i).length + (hi i).length ≤ 2

namespace Plan
variable {α : Type} (p : Plan α)
abbrev Piece (α : Type) := Sum (List α) Nat

def cut (p : Plan α) (buf : List α) : Seq → List (Piece α)
  | [] => [.inl buf]
  | .lit a :: xs => p.cut (buf ++ [p.letter a]) xs
  | .var i :: xs =>
    if p.live i then .inl (buf ++ p.lo i) :: .inr i :: p.cut (p.hi i) xs
    else p.cut (buf ++ p.lo i ++ p.hi i) xs

def emit (out : List α → List Nat) : Piece α → Seq
  | .inl xs => (out xs).map .lit
  | .inr i => [.var i]

def transform (out : List α → List Nat) (u : Seq) :=
  (p.cut [] u).flatMap (emit out)

structure Forward (val : α → List Nat) (C : List Nat → List Nat)
    (f g : Valuation) : Prop where
  lit : ∀ a, val (p.letter a) = [a]
  drop : ∀ i, p.live i = false → f i = (p.lo i).flatMap val ++ (p.hi i).flatMap val
  keep : ∀ i, p.live i = true → ∀ x y,
    C (x ++ (f i ++ y)) =
    C (x ++ (p.lo i).flatMap val) ++ (g i ++ C ((p.hi i).flatMap val ++ y))

variable {p} {v : α → List Nat} {C : List Nat → List Nat} {f g : Valuation}

theorem Forward.word (a : p.Forward v C f g) (buf : List α) (u : Seq) :
    eval g ((p.cut buf u).flatMap (emit (fun l => C (l.flatMap v)))) =
      C (buf.flatMap v ++ eval f u) := by
  induction u generalizing buf with
  | nil => simp [cut,emit, show eval f [] = [] from rfl]
  | cons x xs ih =>
    cases x with
    | lit b =>
      rw [cut, ih]
      simp [eval,expand,a.lit]
    | var i =>
      rw [cut]
      split
      · rename_i live
        rw [List.flatMap_cons,List.flatMap_cons,eval_append,eval_append,ih,emit,emit,eval_map]
        simpa only [List.flatMap_append,eval, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, expand] using (a.keep i live (buf.flatMap v) (eval f xs)).symm
      · rename_i dead
        rw [ih]
        simp [eval,expand,a.drop i (by simpa using dead)]

theorem Forward.models (a : p.Forward v C f g) {s : System} (h : Models f s) :
    Models g (change (p.transform (fun l => C (l.flatMap v))) s) := by
  intro e he
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp he
  simp only [transform,a.word,h t ht]

def buffers (s : System) : List (List α) :=
  ((sides s).flatMap (p.cut [])).filterMap Sum.getLeft?

def restore (p : Plan α) (v : α → List Nat) (D : Nat → List Nat) (g : Valuation) : Valuation :=
  fun i => (p.lo i).flatMap v ++ (if p.live i then (g i).flatMap D else []) ++ (p.hi i).flatMap v

theorem restore_size {n b : Nat} (D : Nat → List Nat) (vg : ∀ a, (v a).length ≤ n)
    (dg : ∀ a, (D a).length ≤ n) (hg : Short g b) : Short (p.restore v D g) (n * (b + 2)) := by
  intro i
  have h := Nat.mul_le_mul_left n (p.size i)
  rw [Nat.mul_add] at h
  have hlo := flat_size v n vg (p.lo i)
  have hhi := flat_size v n vg (p.hi i)
  have hm := Nat.le_trans (flat_size D n dg (g i)) (Nat.mul_le_mul_left n (hg i))
  simp only [restore,List.length_append, Nat.mul_add]
  split
  · omega
  · simp only [List.length_nil]; omega

theorem backward {s : System} {out : List α → List Nat} {D : Nat → List Nat}
    (lit : ∀ a, v (p.letter a) = [a])
    (dec : ∀ l ∈ p.buffers s, (out l).flatMap D = l.flatMap v)
    (hg : Models g (change (p.transform out) s)) :
    Models (p.restore v D g) s := by
  have word (u : Seq) (mu : u ∈ sides s) :
      (eval g (p.transform out u)).flatMap D = eval (p.restore v D g) u := by
    have ok : ∀ l, Sum.inl l ∈ p.cut [] u → (out l).flatMap D = l.flatMap v := by
      intro l hl
      apply dec
      exact List.mem_filterMap.mpr ⟨Sum.inl l, List.mem_flatMap.mpr ⟨u,mu,hl⟩, rfl⟩
    unfold transform
    suffices ∀ buf, (∀ l, Sum.inl l ∈ p.cut buf u → (out l).flatMap D = l.flatMap v) →
        (eval g ((p.cut buf u).flatMap (emit out))).flatMap D =
          buf.flatMap v ++ eval (p.restore v D g) u by simpa using this [] ok
    clear mu ok
    induction u with
    | nil =>
      intro buf all
      simpa [cut,emit, show eval (p.restore v D g) [] = [] from rfl] using all buf (by simp [cut])
    | cons x xs ih =>
      intro buf all
      cases x with
      | lit a =>
        rw [cut] at all ⊢
        rw [ih _ all]
        simp [eval,expand,lit]
      | var i =>
        rw [cut] at all ⊢
        split at all
        · rename_i hi
          have here := all (buf ++ p.lo i) (by simp)
          rw [if_pos hi, List.flatMap_cons, List.flatMap_cons,eval_append,eval_append,
              emit, emit, eval_map, List.flatMap_append,List.flatMap_append, here,
              ih _ (fun l h => all l (by simp [h]))]
          simp [eval,expand,restore,hi]
        · rename_i hi
          rw [if_neg hi, ih _ all]
          simp [eval,expand,restore,hi]
  intro t ht
  rw [← word t.1 (List.mem_flatMap.mpr ⟨t,ht,by simp⟩),
      ← word t.2 (List.mem_flatMap.mpr ⟨t,ht,by simp⟩)]
  exact congrArg (List.flatMap D) (hg _ (List.mem_map.mpr ⟨t,ht,rfl⟩))
end Plan
end Risp.HandlerGroup.Recompress
