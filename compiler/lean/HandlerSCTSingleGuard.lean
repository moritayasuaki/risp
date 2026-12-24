import HandlerSCTSingleTight

/-!
Counting lemmas for the logarithmic selector guard.

The rows below are observations on completions coming from codewords.
The construction must supply the code, all required completions, and
their interpretation as actual layers. The lemmas separate the rows,
count the middle-layer labels, and bound sharing after separation.
They do not postulate a lower bound on the running time of a solver.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.SingleGuard

/-- P records the tested core bits, V the tested tag bits and H the
remaining tag bits. The marker is none until the j bit is tested.
The active function records the truth values of the attachments. -/
structure Row (P V H : Type) where
  core : P
  marker : Option Bool
  tag : V
  active : V × H → Bool
  twice : ∀ t, active t = true → ∃ u, u ≠ t ∧ active u = true

variable {P V H : Type}

/-- Probe with the core suffix of a codeword whose prefix is p,
j bit is b and tag is t. Fill the remaining selector bits with j and h.
If the j bit mismatches, only the codeword's tag controls the output. -/
noncomputable def Row.probe (r : Row P V H) (p : P) (b : Bool) (t : V × H)
    (j : Bool) (h : H) : Bool := by
  classical
  exact if r.core = p then
    if r.marker.getD j = b then decide ((r.tag,h) = t) else r.active t
    else false

/-- Distinct rows are distinguishable even after arbitrary data
completions. In the opposite-marker case equality would make the
second row's active tag set a singleton, contradicting duplication. -/
theorem separate (h : H) {r s : Row P V H} (stage : r.marker.isSome = s.marker.isSome)
    (agree : r.probe = s.probe) : r = s := by
  classical
  have eq (p b t j w) : r.probe p b t j w = s.probe p b t j w := by rw [agree]
  let a := r.marker.getD false
  have core : s.core = r.core := by
    apply Classical.byContradiction
    intro ne
    have := eq r.core a (r.tag,h) false h
    simp [Row.probe,a,ne] at this
  have marker : s.marker.getD false = a := by
    apply Classical.byContradiction
    intro diff
    have singleton (t : V × H) : s.active t = true ↔ (r.tag,h) = t := by
      have e := eq r.core a t false h
      unfold a at diff e
      simp [Row.probe,core,diff] at e
      rw [← e]
      simp
    obtain ⟨u,ne,hit⟩ := s.twice _ ((singleton _).mpr rfl)
    exact ne ((singleton u).mp hit).symm
  have same : r.marker = s.marker := by
    unfold a at marker
    cases hr : r.marker <;> cases hs : s.marker <;> simp [hr,hs] at marker stage ⊢
    exact marker.symm
  have tag : s.tag = r.tag := by
    have := eq r.core a (r.tag,h) false h
    simpa [Row.probe,core,← same,a] using this
  have act : r.active = s.active := by
    funext t
    have := eq r.core (!a) t false h
    simpa [Row.probe,core,← same,a] using this
  cases r
  cases s
  simp_all

private theorem mapped {α β : Type} (xs : List α) (f : α → β) (nd : xs.Nodup)
    (one : ∀ a ∈ xs, ∀ b ∈ xs, f a = f b → a = b) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih tail (fun a ha b hb => one a (by simp [ha]) b (by simp [hb]))⟩
    intro h
    obtain ⟨y,hy,eq⟩ := List.mem_map.mp h
    exact absent ((one y (by simp [hy]) x List.mem_cons_self eq) ▸ hy)

/-- One row per selector assignment plus a second data outcome for
each tested core prefix. Node identity implies identical observations. -/
theorem early {Node : Type} (h : H) (xs : List (Row P V H)) (layer : List Node)
    (node : Row P V H → Node) (stage : Bool) (q l : Nat)
    (distinct : xs.Nodup) (number : xs.length = 2^(q+l) + 2^q)
    (tested : ∀ r ∈ xs, r.marker.isSome = stage)
    (present : ∀ r ∈ xs, node r ∈ layer)
    (read : ∀ r ∈ xs, ∀ s ∈ xs, node r = node s → r.probe = s.probe) :
    2^(q+l) + 2^q ≤ layer.length := by
  classical
  have nd := mapped xs node distinct (fun r hr s hs eq =>
    separate h ((tested r hr).trans (tested s hs).symm) (read r hr s hs eq))
  have sub : xs.map node ⊆ layer := by
    intro x hx
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hx
    exact present r hr
  simpa [number] using size_le nd sub

private def grid {α β : Type} (as : List α) (bs : List β) :=
  as.flatMap fun a => bs.map fun b => (a,b)

private theorem grid_length {α β : Type} (as : List α) (bs : List β) :
    (grid as bs).length = as.length * bs.length := by
  induction as with
  | nil => simp [grid]
  | cons a as ih =>
    unfold grid at *
    simp only [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,
      Nat.succ_mul,Nat.add_comm]

private theorem grid_mem {α β : Type} {as : List α} {bs : List β} {a : α} {b : β}
    (x : a ∈ as) (y : b ∈ bs) : (a,b) ∈ grid as bs :=
  List.mem_flatMap.mpr ⟨a,x,List.mem_map_of_mem y⟩

/-- In the middle case a codeword of the chosen tag is determined
by its charged node and two kernel offsets. One kernel has at most
eight elements, the other at most 2^(K−q). This counts the resulting
nodes without assuming their number or enumerating cosets. -/
theorem middle {Word Node U V : Type} (words : List Word) (layer : List Node)
    (left : List U) (right : List V) (node : Word → Node)
    (u : Word → U) (v : Word → V) {K δ q : Nat} (room : q ≤ K) (gap : δ+3 ≤ q)
    (nd : words.Nodup) (tags : 2^(K-δ) ≤ words.length)
    (small : left.length ≤ 8) (large : right.length ≤ 2^(K-q))
    (present : ∀ w ∈ words, node w ∈ layer ∧ u w ∈ left ∧ v w ∈ right)
    (recover : ∀ w ∈ words, ∀ z ∈ words, node w = node z → u w = u z → v w = v z → w = z) :
    2^(q-3-δ) ≤ layer.length := by
  classical
  let triple (w : Word) := (node w,u w,v w)
  have unique := mapped words triple nd (by
    intro w hw z hz eq
    obtain ⟨a,b,c⟩ := show node w = node z ∧ u w = u z ∧ v w = v z by simpa [triple] using eq
    exact recover w hw z hz a b c)
  have sub : words.map triple ⊆ grid layer (grid left right) := by
    intro t ht
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp ht
    obtain ⟨a,b,c⟩ := present w hw
    exact grid_mem a (grid_mem b c)
  have n := size_le unique sub
  rw [List.length_map,grid_length,grid_length] at n
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 8 * 2^(K-q) from
    Nat.mul_pos (by decide) (Nat.pow_pos (by decide)))
  calc
    _ = 2^(K-δ) := by
      rw [show 8 = 2^3 by decide,← Nat.pow_add,← Nat.pow_add]
      congr 1
      omega
    _ ≤ words.length := tags
    _ ≤ layer.length * (left.length * right.length) := n
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul small large)

/-- After the prefix determines at most one codeword, a data node
can support only one nonconstant restriction, even if exposed by
different selector assignments. Count the shared restricted images. -/
theorem late {Node Residual Word : Type} (original : List Node) (data : List Residual)
    (selected : Node → Word → Prop) (residual : Node → Word → Residual)
    (unique : ∀ n ∈ original, ∀ w z, selected n w → selected n z → w = z)
    (cover : ∀ r ∈ data, ∃ n ∈ original, ∃ w, selected n w ∧ residual n w = r)
    (distinct : data.Nodup) : data.length ≤ original.length := by
  classical
  let project (n : Node) : Option Residual :=
    if h : ∃ w, selected n w then some (residual n h.choose) else none
  have sub : data ⊆ original.filterMap project := by
    intro r hr
    obtain ⟨n,hn,w,hw,rfl⟩ := cover r hr
    refine List.mem_filterMap.mpr ⟨n,hn,?_⟩
    have seen : ∃ w, selected n w := ⟨w,hw⟩
    simp only [project,dif_pos seen,unique n hn _ _ seen.choose_spec hw]
  exact Nat.le_trans (size_le distinct sub) (List.length_filterMap_le ..)

#print axioms separate
#print axioms early
#print axioms middle
#print axioms late

private def total {X : Type} (xs : List X) (f : X → Nat) := (xs.map f).sum

private theorem total_add {X : Type} (xs : List X) (f g : X → Nat) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    omega

private theorem total_lb {X : Type} (xs : List X) (f : X → Nat) (d : Nat)
    (h : ∀ x ∈ xs, d ≤ f x) : xs.length * d ≤ total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (h x List.mem_cons_self)
      (ih (fun a ha => h a (List.mem_cons_of_mem _ ha)))

private theorem binary_total {X : Type} (xs : List X) (bit : X → Bool) (u v : Nat) :
    total xs (fun x => if bit x then u else v) =
      xs.countP bit * u + (xs.length - xs.countP bit) * v := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have h : xs.countP bit ≤ xs.length := List.countP_le_length
    change (if bit x then u else v) + total xs _ = _
    rw [ih,List.countP_cons,List.length_cons]
    cases e : bit x
    · simp only [Bool.false_eq_true,if_false,Nat.add_zero]
      rw [show xs.length + 1 - xs.countP bit = xs.length - xs.countP bit + 1 by omega,Nat.succ_mul]
      omega
    · simp only [if_true,Nat.add_sub_add_right,Nat.succ_mul]
      omega

private def diff {X : Type} (bit : X → Bool) (x y : X) : Nat :=
  if bit x then (if bit y then 0 else 1) else (if bit y then 1 else 0)

private theorem pairs {X : Type} (xs : List X) (length : xs.length = 8) (bit : X → Bool) :
    total xs (fun x => total xs (diff bit x)) ≤ 32 := by
  have inner (x : X) : total xs (diff bit x) =
      if bit x then xs.length - xs.countP bit else xs.countP bit := by
    unfold diff
    cases e : bit x <;> simp [binary_total]
  simp only [inner]
  rw [binary_total,length]
  have h : xs.countP bit ≤ 8 := length ▸ List.countP_le_length
  generalize xs.countP bit = j at *
  have cases : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7 ∨ j = 8 := by omega
  rcases cases with h|h|h|h|h|h|h|h|h <;> rw [h] <;> decide

/-- Hamming distance measured only on the possibly nonzero coordinates. -/
def distance {X : Type} (bits : List (X → Bool)) (x y : X) :=
  total bits fun bit => diff bit x y

private theorem pair_bound {X : Type} (xs : List X) (length : xs.length = 8)
    (bits : List (X → Bool)) :
    total xs (fun x => total xs (distance bits x)) ≤ bits.length * 32 := by
  induction bits with
  | nil =>
    have zero : total xs (fun _ => 0) = 0 := by
      exact (binary_total xs (fun _ => false) 0 0).trans (by simp)
    simp [show ∀ x : X, distance [] x = fun _ => 0 from fun _ => rfl,zero]
  | cons b bits ih =>
    have e (x y : X) : distance (b :: bits) x y = diff b x y + distance bits x y := rfl
    simp only [show ∀ x, distance (b :: bits) x = fun y => diff b x y + distance bits x y
      from fun x => funext (e x),total_add,List.length_cons,Nat.succ_mul]
    have := pairs xs length b
    omega

/-- A small-support kernel has fewer than eight words. In any eight
distinct words the 56 ordered pairs must each differ at least d times,
but one binary coordinate distinguishes at most 32 ordered pairs. -/
theorem plotkin {X : Type} (words : List X) (bits : List (X → Bool)) {d H : Nat}
    (nd : words.Nodup) (strong : H < 3*d) (short : 12*bits.length ≤ 7*H)
    (far : ∀ x ∈ words, ∀ y ∈ words, x ≠ y → d ≤ distance bits x y) :
    words.length < 8 := by
  classical
  apply Classical.byContradiction
  intro n
  let xs := words.take 8
  have length : xs.length = 8 := by simp only [xs,List.length_take]; omega
  have distinct : xs.Nodup := nd.sublist (List.take_sublist ..)
  have row (x : X) (hx : x ∈ xs) : 7*d ≤ total xs (distance bits x) := by
    have lb := total_lb xs (fun y => distance bits x y + if y == x then d else 0) d (by
      intro y hy
      by_cases eq : x = y
      · simp [eq]
      · exact Nat.le_trans (far x (List.mem_of_mem_take hx) y (List.mem_of_mem_take hy) eq)
          (Nat.le_add_right ..))
    rw [total_add,binary_total,← List.count_eq_countP,distinct.count,if_pos hx,length] at lb
    omega
  have lb := total_lb xs (fun x => total xs (distance bits x)) (7*d) row
  have ub := pair_bound xs length bits
  rw [length] at lb
  omega

#print axioms plotkin

/-- The concrete guard constants give strictly more new nodes than
the entire data budget before separation. A support of at most
H/2 + δ + 1 coordinates satisfies the Plotkin bound above. -/
theorem parameters {δ M : Nat} (large : 6 ≤ δ) (room : M+1 < 2^δ) :
    let q := 2*δ+4
    let K := 256*δ
    let H := 32*K
    q + δ + 1 < K/64 ∧ 3*(q+δ+1) < H ∧
    12*(H/2 + δ + 1) ≤ 7*H ∧
    M+1 < 2^q ∧ M+1 < 2^(q-3-δ) := by
  dsimp only
  refine ⟨by omega,by omega,by omega,?_,?_⟩ <;>
    exact Nat.lt_of_lt_of_le room (Nat.pow_le_pow_right (by decide) (by omega))

#print axioms parameters

end Risp.HandlerGroup.SizeChange.ROBDD.Exact.SingleGuard
