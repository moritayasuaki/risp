import HandlerSCTSingleGuard

/-!
A finite deterministic search for a selector code. Row reversal turns
a Toeplitz matrix into a Hankel matrix. Using the latter gives the same
matrix family for the transpose, with the same binary seed. One extra
unused seed bit keeps the integer counts simple.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.SelectCode

abbrev Bits := List Bool

def entries : Nat → List Bits
  | 0 => [[]]
  | n+1 => (entries n).map (false :: ·) ++ (entries n).map (true :: ·)

theorem entries_length (n : Nat) : (entries n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [entries,ih,Nat.pow_succ,Nat.mul_two]

theorem entries_mem {n : Nat} {s : Bits} : s ∈ entries n ↔ s.length = n := by
  induction n generalizing s with
  | zero => simp [entries]
  | succ n ih =>
    cases s with
    | nil => simp [entries]
    | cons b s => cases b <;> simp [entries,ih]

private theorem mapped {α β : Type} {xs : List α} {f : α → β} (nd : xs.Nodup)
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

theorem entries_unique (n : Nat) : (entries n).Nodup := by
  induction n with
  | zero => simp [entries]
  | succ n ih =>
    rw [entries,List.nodup_append]
    refine ⟨mapped ih (by simp),mapped ih (by simp),?_⟩
    simp

def dot : Bits → Bits → Bool
  | [], _ => false
  | b::bs, s => (b && s.headD false) ^^ dot bs s.tail

def product (s u : Bits) (m : Nat) : Bits :=
  (List.range m).map fun j => dot u (s.drop j)

def encode (m : Nat) (s u : Bits) := u ++ product s u m

theorem product_length (s u m) : (product s u m).length = m := by simp [product]

theorem encode_length (s u m) : (encode m s u).length = u.length + m := by
  simp [encode,product_length]

/-- Reveal the first effective diagonal of a row, given all later bits. -/
private theorem row {u s t : Bits} (nz : true ∈ u)
    (enough : u.length ≤ s.length) (same : s.length = t.length)
    (eq : dot u s = dot u t)
    (tail : s.drop (u.idxOf true + 1) = t.drop (u.idxOf true + 1)) :
    s.drop (u.idxOf true) = t.drop (u.idxOf true) := by
  induction u generalizing s t with
  | nil => contradiction
  | cons b bs ih =>
    cases s with
    | nil => simp at enough
    | cons x xs =>
      cases t with
      | nil => simp at same
      | cons y ys =>
        cases b
        · simp [List.idxOf_cons] at nz enough same tail ⊢
          exact ih nz enough same (by simpa [dot] using eq) tail
        · simp at tail ⊢
          subst ys
          cases x <;> cases y <;> simp_all [dot]

/-- The product determines a contiguous block of m seed bits from
right to left when the remaining bits are given. -/
private theorem recover {u s t : Bits} {m : Nat} (nz : true ∈ u)
    (enough : u.length + m ≤ s.length) (same : s.length = t.length)
    (eq : product s u m = product t u m)
    (tail : s.drop (u.idxOf true + m) = t.drop (u.idxOf true + m)) :
    s.drop (u.idxOf true) = t.drop (u.idxOf true) := by
  simp only [product,List.map_inj_left,List.mem_range] at eq
  induction m with
  | zero => exact tail
  | succ m ih =>
    refine ih (by omega) ?_ (fun i h => eq i (by omega))
    have bit := eq m (by omega)
    have suffix : (s.drop m).drop (u.idxOf true + 1) = (t.drop m).drop (u.idxOf true + 1) := by
      rw [List.drop_drop,List.drop_drop,show m + (u.idxOf true + 1) = u.idxOf true + (m+1) by omega]
      exact tail
    have e := row nz (by rw [List.length_drop]; omega) (by simp [same]) bit suffix
    simpa [List.drop_drop,Nat.add_comm m] using e

private def witness (m : Nat) (s u : Bits) :=
  (encode m s u, s.take (u.idxOf true) ++ s.drop (u.idxOf true + m))

private theorem witness_length {m : Nat} {s u : Bits} (nz : true ∈ u)
    (len : s.length = u.length + m) : (witness m s u).2.length = u.length := by
  have := List.idxOf_lt_length_iff.mpr nz
  simp only [witness,List.length_append,List.length_take,List.length_drop]
  omega

private theorem witness_inj {m : Nat} {s t u v : Bits} (nz : true ∈ u)
    (len : s.length = u.length + m) (same : s.length = t.length)
    (fixed : u.length = v.length) (e : witness m s u = witness m t v) : s = t := by
  obtain ⟨first,second⟩ := Prod.mk.inj e
  have ueq : u = v := by
    have a := congrArg (List.take u.length) first
    unfold encode at a
    rwa [List.take_left,fixed,List.take_left] at a
  subst v
  have peq := List.append_cancel_left first
  let j := u.idxOf true
  have lt : j ≤ s.length := by have : j < u.length := List.idxOf_lt_length_iff.mpr nz; omega
  have left : s.take j = t.take j := by
    have a := congrArg (List.take j) second
    have ls : (s.take j).length = j := by simp [Nat.min_eq_left lt]
    have lt' : (t.take j).length = j := by simp [← same,Nat.min_eq_left lt]
    rwa [List.take_append_of_le_length (Nat.le_of_eq ls.symm),
      List.take_append_of_le_length (Nat.le_of_eq lt'.symm),List.take_take,List.take_take,Nat.min_self] at a
  have right := recover nz (Nat.le_of_eq len.symm) same peq (List.append_cancel_left
    (by rw [left] at second; exact second))
  exact (List.take_append_drop j s).symm.trans (by rw [left,right,List.take_append_drop])

def weight (u : Bits) := u.count true

def ball (h d : Nat) := (entries h).filter fun u => decide (weight u ≤ d)

private def mass (p : Nat) (u : Bits) := (2^p)^(u.length - weight u)

private theorem mass_sum (xs : List Bits) (p : Nat) :
    ((xs.map (false :: ·)).map (mass p)).sum = 2^p * (xs.map (mass p)).sum ∧
    ((xs.map (true :: ·)).map (mass p)).sum = (xs.map (mass p)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have count : weight x ≤ x.length := List.count_le_length
    have no : mass p (false::x) = 2^p * mass p x := by
      have h : weight (false::x) = weight x := by simp [weight]
      rw [mass,mass,h,List.length_cons,show x.length+1-weight x = x.length-weight x + 1 by omega,
        Nat.pow_succ,Nat.mul_comm]
    have yes : mass p (true::x) = mass p x := by simp [mass,weight]
    simp only [List.map_cons,List.sum_cons,no,yes,ih.1,ih.2,Nat.mul_add,and_self]

private theorem total_mass (h p : Nat) :
    ((entries h).map (mass p)).sum = (2^p+1)^h := by
  induction h with
  | zero => rfl
  | succ h ih =>
    obtain ⟨a,b⟩ := mass_sum (entries h) p
    rw [entries,List.map_append,List.sum_append,a,b,ih,Nat.pow_succ,Nat.mul_comm,Nat.mul_succ]

private theorem lower_mass (xs : List Bits) (h p d : Nat)
    (len : ∀ u ∈ xs, u.length = h) :
    (xs.filter fun u => decide (weight u ≤ d)).length * 2^(p*(h-d)) ≤
    (xs.map (mass p)).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have tl := ih (fun y m => len y (List.mem_cons_of_mem _ m))
    rw [List.filter_cons,List.map_cons,List.sum_cons]
    split
    · rename_i e
      have low : 2^(p*(h-d)) ≤ mass p x := by
        rw [mass,len x List.mem_cons_self,Nat.pow_mul]
        exact Nat.pow_le_pow_right (Nat.pow_pos (by decide)) (Nat.sub_le_sub_left (of_decide_eq_true e) _)
      rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add low tl
    · exact Nat.le_trans tl (Nat.le_add_left ..)

/-- Integral version of the binomial volume estimate. Assigning
weight 2^p to a zero and weight 1 to a one gives mass (2^p+1)^h. -/
theorem volume {h k d p q : Nat} (hi : (2^p+1)^h ≤ 2^q)
    (cap : q + (k+2) ≤ h + p*(h-d)) :
    (ball h d).length * 2^(k+2) ≤ 2^h := by
  have m := lower_mass (entries h) h p d (fun _ mem => entries_mem.mp mem)
  rw [total_mass] at m
  apply Nat.le_of_mul_le_mul_right _ (Nat.pow_pos (by decide : 0 < 2) (n := p*(h-d)))
  rw [Nat.mul_right_comm,← Nat.pow_add]
  exact Nat.le_trans (Nat.mul_le_mul_right _ (Nat.le_trans m hi)) (by
    rw [← Nat.pow_add]
    exact Nat.pow_le_pow_right (by decide) cap)

private theorem primal_vol {δ : Nat} (pos : 1 ≤ δ) :
    (ball (8192*δ) (8192*δ/3)).length * 2^(256*δ+2) ≤ 2^(8192*δ) := by
  have h : (2^1+1 : Nat)^32 ≤ 2^51 := by decide
  apply volume (p := 1) (q := 51 * (256*δ))
  · rw [show 8192*δ = 32 * (256*δ) by omega,Nat.pow_mul _ 32,Nat.pow_mul 2 51]
    exact Nat.pow_le_pow_left h _
  · omega

set_option exponentiation.threshold 1200 in
private theorem dual_vol {δ : Nat} (pos : 1 ≤ δ) :
    (ball (8192*δ) (4*δ)).length * 2^(7936*δ+2) ≤ 2^(8192*δ) := by
  have h : (2^8+1 : Nat)^128 ≤ 2^1025 := by decide +kernel
  apply volume (p := 8) (q := 1025 * (64*δ))
  · rw [show 8192*δ = 128 * (64*δ) by omega,Nat.pow_mul _ 128,Nat.pow_mul 2 1025]
    exact Nat.pow_le_pow_left h _
  · omega

private def grid (xs ys : List Bits) := xs.flatMap fun a => ys.map (a, ·)

private theorem grid_length (xs ys : List Bits) :
    (grid xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [grid]
  | cons x xs ih =>
    unfold grid at *
    simp [ih,Nat.succ_mul,Nat.add_comm]

/-- A nonzero message witnessing a too-light word, or none. -/
def failure (k m d : Nat) (s : Bits) : Option Bits :=
  (entries k).find? fun u => decide (true ∈ u ∧ weight (encode m s u) ≤ d)

def rejects (k m d : Nat) (s : Bits) := (failure k m d s).isSome

private def why (k m d : Nat) (s : Bits) := (failure k m d s).getD []

private theorem reason {k m d : Nat} {s : Bits} (bad : rejects k m d s = true) :
    (why k m d s).length = k ∧ true ∈ why k m d s ∧
    weight (encode m s (why k m d s)) ≤ d := by
  unfold rejects at bad
  unfold why
  cases h : failure k m d s with
  | none => simp [h] at bad
  | some u =>
    unfold failure at h
    have good := List.find?_some h
    exact ⟨entries_mem.mp (List.mem_of_find?_eq_some h),of_decide_eq_true good⟩

/-- Bad seeds inject into a low-weight word and exactly k free bits. -/
theorem bad_bound {k m h d : Nat} (sum : k+m = h) :
    ((entries h).filter (rejects k m d)).length ≤ (ball h d).length * 2^k := by
  let xs := (entries h).filter (rejects k m d)
  let mark (s) := witness m s (why k m d s)
  have nd : (xs.map mark).Nodup := by
    apply mapped ((entries_unique h).filter _)
    intro s hs t ht eq
    obtain ⟨i,x⟩ := List.mem_filter.mp hs
    obtain ⟨j,y⟩ := List.mem_filter.mp ht
    obtain ⟨l,nz,_⟩ := reason x
    have r := (reason y).1
    exact witness_inj nz (by rw [l,sum,entries_mem.mp i])
      ((entries_mem.mp i).trans (entries_mem.mp j).symm) (l.trans r.symm) eq
  have sub : xs.map mark ⊆ grid (ball h d) (entries k) := by
    intro e mem
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
    obtain ⟨i,x⟩ := List.mem_filter.mp hs
    obtain ⟨l,nz,low⟩ := reason x
    have raw : encode m s (why k m d s) ∈ ball h d := by
      apply List.mem_filter.mpr
      exact ⟨entries_mem.mpr (by rw [encode_length,l,sum]),decide_eq_true low⟩
    have spare : (witness m s (why k m d s)).2 ∈ entries k := by
      apply entries_mem.mpr
      rw [witness_length nz (by rw [l,sum,entries_mem.mp i]),l]
    exact List.mem_flatMap.mpr ⟨_,raw,List.mem_map_of_mem spare⟩
  simpa only [grid_length,entries_length,List.length_map] using size_le nd sub

/-- Use one extra seed bit at the boundary. It is counted in both
failure bounds and entails no extra premise. -/
def ok (δ : Nat) (s : Bits) :=
  !(rejects (256*δ) (7936*δ) (8192*δ/3) s || rejects (7936*δ) (256*δ) (4*δ) s)

def seed (δ : Nat) := ((entries (8192*δ)).find? (ok δ)).getD []

private theorem found {δ : Nat} (pos : 1 ≤ δ) :
    ((entries (8192*δ)).find? (ok δ)).isSome = true := by
  let xs := entries (8192*δ)
  let a := rejects (256*δ) (7936*δ) (8192*δ/3)
  let b := rejects (7936*δ) (256*δ) (4*δ)
  apply List.find?_isSome.mpr
  apply Classical.byContradiction
  intro no
  have sub : xs ⊆ xs.filter a ++ xs.filter b := by
    intro s m
    apply List.mem_append.mpr
    by_cases hit : a s = true
    · exact .inl (List.mem_filter.mpr ⟨m,hit⟩)
    refine .inr (List.mem_filter.mpr ⟨m,?_⟩)
    apply Classical.byContradiction
    intro miss
    apply no
    refine ⟨s,m,?_⟩
    change (!(a s || b s)) = true
    simp [Bool.eq_false_iff.mpr hit,Bool.eq_false_iff.mpr miss]
  have big := size_le (entries_unique _) sub
  change xs.length ≤ _ at big
  rw [List.length_append] at big
  have pa : (xs.filter a).length * 4 ≤ xs.length := by
    have hi := primal_vol pos
    rw [Nat.pow_add,← Nat.mul_assoc] at hi
    rw [show xs.length = 2^(8192*δ) from entries_length _]
    exact Nat.le_trans (Nat.mul_le_mul_right 4 (bad_bound (by omega :
      256*δ + 7936*δ = 8192*δ))) hi
  have pb : (xs.filter b).length * 4 ≤ xs.length := by
    have hi := dual_vol pos
    rw [Nat.pow_add,← Nat.mul_assoc] at hi
    rw [show xs.length = 2^(8192*δ) from entries_length _]
    exact Nat.le_trans (Nat.mul_le_mul_right 4 (bad_bound (by omega :
      7936*δ + 256*δ = 8192*δ))) hi
  have l : 0 < xs.length := by rw [show xs.length = 2^(8192*δ) from entries_length _]; exact Nat.pow_pos (by decide)
  omega

theorem seed_spec {δ : Nat} (pos : 1 ≤ δ) :
    (seed δ).length = 8192*δ ∧ ok δ (seed δ) = true := by
  have hit := found pos
  unfold seed
  cases e : (entries (8192*δ)).find? (ok δ) with
  | none => simp [e] at hit
  | some s => exact ⟨entries_mem.mp (List.mem_of_find?_eq_some e),List.find?_some e⟩

private theorem heavy {k m d : Nat} {s u : Bits} (no : rejects k m d s = false)
    (len : u.length = k) (nz : true ∈ u) : d < weight (encode m s u) := by
  apply Nat.lt_of_not_ge
  intro bad
  have hit : rejects k m d s = true := List.find?_isSome.mpr
    ⟨u,entries_mem.mpr len,decide_eq_true ⟨nz,bad⟩⟩
  exact Bool.noConfusion (hit.symm.trans no)

theorem primal {δ : Nat} (pos : 1 ≤ δ) {u : Bits} (len : u.length = 256*δ)
    (nz : true ∈ u) : 8192*δ/3 < weight (encode (7936*δ) (seed δ) u) := by
  have ok' := (seed_spec pos).2
  simp only [ok,Bool.not_eq_true',Bool.or_eq_false_iff] at ok'
  exact heavy ok'.1 len nz

theorem dual {δ : Nat} (pos : 1 ≤ δ) {u : Bits} (len : u.length = 7936*δ)
    (nz : true ∈ u) : 4*δ < weight (encode (256*δ) (seed δ) u) := by
  have ok' := (seed_spec pos).2
  simp only [ok,Bool.not_eq_true',Bool.or_eq_false_iff] at ok'
  exact heavy ok'.2 len nz

#print axioms seed_spec
#print axioms primal
#print axioms dual

/-! ## Linear operations over the binary alphabet -/

def add (x y : Bits) := List.zipWith Bool.xor x y

def zero (n : Nat) := List.replicate n false

variable {x y u v s a b mask : Bits} {k m n δ : Nat}

@[simp] theorem zero_length (n : Nat) : (zero n).length = n := by simp [zero]

theorem add_length (e : x.length = y.length) : (add x y).length = x.length := by
  simp [add,e]

theorem add_cancel (e : x.length = y.length) : add (add x y) y = x := by
  induction x generalizing y with
  | nil => simp [add]
  | cons a x ih =>
    cases y with
    | nil => contradiction
    | cons b y =>
      change ((a ^^ b) ^^ b) :: add (add x y) y = _
      rw [ih (by simpa using e)]
      simp

theorem add_ne (e : x.length = y.length) (ne : x ≠ y) : true ∈ add x y := by
  induction x generalizing y with
  | nil => exact (ne (List.length_eq_zero_iff.mp e.symm).symm).elim
  | cons a x ih =>
    cases y with
    | nil => contradiction
    | cons b y =>
      change true ∈ (a ^^ b) :: add x y
      by_cases h : a = b
      · subst b
        exact List.mem_cons_of_mem _ (ih (by simpa using e) (by simpa using ne))
      cases a <;> cases b <;> simp_all

theorem dot_zero (x : Bits) (n : Nat) : dot (zero n) x = false := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [show zero (n+1) = false :: zero n from List.replicate_succ ..,dot,ih]; rfl

theorem dot_zero_right (x : Bits) (n : Nat) : dot x (zero n) = false := by
  induction x generalizing n with
  | nil => rfl
  | cons b xs ih =>
    cases n with
    | zero => rw [dot,show (zero 0).tail = zero 0 from rfl,ih]; simp [zero]
    | succ n =>
      rw [show zero (n+1) = false :: zero n from List.replicate_succ ..,dot,List.tail_cons,ih]
      simp

theorem dot_symm (e : x.length = y.length) : dot x y = dot y x := by
  induction x generalizing y with
  | nil => obtain rfl := List.length_eq_zero_iff.mp e.symm; rfl
  | cons b xs ih =>
    cases y with
    | nil => contradiction
    | cons c ys =>
      simp [dot,ih (by simpa using e : xs.length = ys.length),Bool.and_comm]

theorem dot_add (e : u.length = v.length) (s : Bits) :
    dot (add u v) s = (dot u s ^^ dot v s) := by
  induction u generalizing v s with
  | nil =>
    have : v = [] := List.length_eq_zero_iff.mp e.symm
    subst v; rfl
  | cons x xs ih =>
    cases v with
    | nil => contradiction
    | cons y ys =>
      change dot ((x ^^ y) :: add xs ys) s = _
      rw [dot.eq_2,dot.eq_2,dot.eq_2,ih (by simpa using e)]
      cases x <;> cases y <;> cases s.headD false <;>
        cases dot xs s.tail <;> cases dot ys s.tail <;> rfl

theorem dot_right (e : u.length = v.length) (same : a.length = u.length) :
    dot a (add u v) = (dot a u ^^ dot a v) := by
  rw [dot_symm (same.trans (add_length e).symm),dot_add e,dot_symm same,dot_symm (same.trans e)]

theorem dot_append (x y : Bits) (len : u.length = v.length) :
    dot (u++x) (v++y) = (dot u v ^^ dot x y) := by
  induction u generalizing v with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp len.symm
    simp [dot]
  | cons a u ih =>
    cases v with
    | nil => contradiction
    | cons b v =>
      simp [dot,ih (by simpa using len : u.length = v.length)]

theorem product_succ (s u : Bits) (m : Nat) :
    product s u (m+1) = dot u s :: product s.tail u m := by
  simp only [product,List.range_succ_eq_map,List.map_cons,List.drop_zero,List.map_map]
  congr 1
  apply List.map_inj_left.mpr
  intro j _
  simp [← List.drop_one,List.drop_drop,Nat.add_comm]

theorem product_zero (s : Bits) (m n : Nat) : product s (zero n) m = zero m := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    rw [product_succ,dot_zero,ih]
    exact (List.replicate_succ ..).symm

theorem product_add (s : Bits) (e : x.length = y.length) (m : Nat) :
    product s (add x y) m = add (product s x m) (product s y m) := by
  induction m generalizing s with
  | zero => rfl
  | succ m ih =>
    rw [product_succ,product_succ,product_succ,dot_add e,ih]
    rfl

theorem encode_add (s : Bits) (e : x.length = y.length) (m : Nat) :
    encode m s (add x y) = add (encode m s x) (encode m s y) := by
  unfold encode
  rw [product_add s e]
  unfold add
  rw [List.zipWith_append e]

/-- The same seed implements the transposed matrix. -/
theorem transpose (s x y : Bits) :
    dot x (product s y x.length) = dot y (product s x y.length) := by
  match x,y with
  | [],v =>
    rw [show ([] : Bits) = zero 0 from rfl,product_zero s v.length 0,dot_zero_right,dot_zero]
  | u,[] =>
    rw [show ([] : Bits) = zero 0 from rfl,product_zero s u.length 0,dot_zero_right,dot_zero]
  | a::u,b::v =>
    simp only [List.length_cons,product_succ]
    rw [dot.eq_2 _ a u,dot.eq_2 (_ :: _) b v,List.tail_cons,List.tail_cons,
      List.headD_cons,List.headD_cons,transpose s.tail u (b::v),transpose s.tail v (a::u)]
    simp only [List.length_cons,product_succ,dot,List.headD_cons,List.tail_cons]
    rw [transpose s.tail.tail u v]
    cases a <;> cases b <;> simp [Bool.xor_left_comm]
termination_by x.length + y.length
decreasing_by all_goals simp <;> omega

private theorem dot_ext (e : x.length = y.length)
    (test : ∀ f : Bits, f.length = x.length → dot f x = dot f y) : x = y := by
  induction x generalizing y with
  | nil => exact (List.length_eq_zero_iff.mp e.symm).symm
  | cons a x ih =>
    cases y with
    | nil => contradiction
    | cons b y =>
      have tail := ih (by simpa using e : x.length = y.length)
        (fun f len => by simpa [dot] using test (false::f) (by simp [len]))
      subst y
      have hd := test (true::zero x.length) (by simp)
      simpa [dot,dot_zero] using hd

/-- The orthogonal vectors are exactly the dual systematic words
with their two coordinate blocks exchanged. -/
theorem orthogonal_iff (s x y : Bits) :
    (∀ u : Bits, u.length = x.length →
      dot (x++y) (encode y.length s u) = false) ↔
    x = product s y x.length := by
  have rewrite (u : Bits) (hu : u.length = x.length) :
      dot (x++y) (encode y.length s u) =
        (dot u x ^^ dot u (product s y x.length)) := by
    rw [encode,dot_append _ _ hu.symm,dot_symm hu.symm,transpose,hu]
  constructor
  · intro h
    refine dot_ext (by rw [product_length]) ?_
    intro f len
    have same := h f len
    rw [rewrite f len] at same
    simpa using same
  · intro h u hu
    rw [rewrite u hu,← h]
    simp

/-- Every nonzero vector orthogonal to all primal words has large
weight. This lemma handles the coordinate permutation in the dual. -/
theorem dual_weight (pos : 1 ≤ δ) {x : Bits} (len : x.length = 8192*δ)
    (nz : true ∈ x) (orth : ∀ u : Bits, u.length = 256*δ →
      dot x (encode (7936*δ) (seed δ) u) = false) : 4*δ < weight x := by
  let a := x.take (256*δ)
  let b := x.drop (256*δ)
  have split : x = a++b := (List.take_append_drop _ _).symm
  have ha : a.length = 256*δ := by simp [a,len]
  have hb : b.length = 7936*δ := by simp [b,len]; omega
  have eq : a = product (seed δ) b (256*δ) := by
    rw [← ha,← orthogonal_iff]
    rw [ha,hb,← split]
    exact orth
  have good : true ∈ b := by
    apply Classical.byContradiction
    intro no
    have zeros : b = zero b.length := by
      suffices ∀ c : Bits, true ∉ c → c = zero c.length from this b no
      intro c
      induction c with
      | nil => intro; rfl
      | cons r c ih =>
        intro bad
        cases r
        · rw [List.length_cons,zero,List.replicate_succ]
          exact congrArg (false :: ·) (ih (by simpa using bad))
        · exact False.elim (bad List.mem_cons_self)
    rw [split,eq,zeros,product_zero] at nz
    simp [zero] at nz
  have h := dual pos hb good
  rw [split,eq]
  simpa [encode,weight,Nat.add_comm] using h

private theorem separator (n : Nat) (S : Bits → Prop)
    (empty : S (zero n))
    (closed : ∀ x y : Bits, x.length = n → y.length = n → S x → S y → S (add x y))
    (t : Bits) (len : t.length = n) (miss : ¬S t) :
    ∃ w : Bits, w.length = n ∧ true ∈ w ∧ ∀ x : Bits, x.length = n → S x → dot w x = false := by
  induction n generalizing S t with
  | zero => obtain rfl := List.length_eq_zero_iff.mp len; exact False.elim (miss empty)
  | succ n ih =>
    have lenDrop (x : Bool) (xs : Bits) (h : (x::xs).length = n+1) : xs.length = n := by simpa using h
    by_cases has : ∃ y : Bits, y.length = n ∧ S (true::y)
    · obtain ⟨y,hy,sy⟩ := has
      have small : ∃ x : Bits, x.length = n ∧ ¬ S (false::x) := by
        cases t with
        | nil => contradiction
        | cons a xs =>
          have hx := lenDrop a xs len
          cases a
          · exact ⟨xs,hx,miss⟩
          refine ⟨add xs y,(add_length (hx.trans hy.symm)).trans hx,fun inside => miss ?_⟩
          have h := closed (false::add xs y) (true::y)
            (by simp [add_length (hx.trans hy.symm),hx]) (by simp [hy]) inside sy
          change S (true :: add (add xs y) y) at h
          rw [add_cancel (hx.trans hy.symm)] at h
          exact h
      obtain ⟨x,hx,sx⟩ := small
      obtain ⟨w,hw,nz,row⟩ := ih (fun x => S (false::x))
        (by simpa [zero,List.replicate_succ] using empty)
        (fun a b la lb => closed (false::a) (false::b) (by simp [la]) (by simp [lb])) x hx sx
      refine ⟨dot w y :: w,by simp [hw],List.mem_cons_of_mem _ nz,?_⟩
      intro c hc sc
      cases c with
      | nil => contradiction
      | cons b cs =>
        have hcs := lenDrop b cs hc
        cases b
        · simp [dot,row cs hcs sc]
        have h := row (add cs y) ((add_length (hcs.trans hy.symm)).trans hcs)
          (closed (true::cs) (true::y) hc (by simp [hy]) sc sy)
        rw [dot_right (hcs.trans hy.symm) (hw.trans hcs.symm)] at h
        simpa [dot,Bool.xor_comm] using h
    refine ⟨true::zero n,by simp,by simp,?_⟩
    intro c hc sc
    cases c with
    | nil => contradiction
    | cons b cs =>
      cases b
      · simp [dot,dot_zero]
      exact False.elim (has ⟨cs,lenDrop true cs hc,sc⟩)

/-! ## Projection onto selected coordinates -/

/-- Keep precisely the bits in the mask, zero elsewhere. -/
def project (mask x : Bits) := List.zipWith (· && ·) mask x

theorem project_add (mask x y : Bits) :
    project mask (add x y) = add (project mask x) (project mask y) := by
  induction mask generalizing x y with
  | nil => rfl
  | cons b bs ih =>
    cases x <;> cases y <;> cases b <;>
      simp [project,add,List.zipWith_cons_cons] at ih ⊢ <;> exact ih _ _

private theorem project_sparse (len : a.length = mask.length)
    (test : ∀ x : Bits, x.length = mask.length →
      project mask x = project mask (zero mask.length) → dot a x = false) :
    weight a ≤ weight mask := by
  induction mask generalizing a with
  | nil => obtain rfl := List.length_eq_zero_iff.mp len; exact Nat.le_refl _
  | cons b bs ih =>
    cases a with
    | nil => contradiction
    | cons c cs =>
      have tl := ih (by simpa using len : cs.length = bs.length) (by
        intro x lx e
        have h := test (false::x) (by simp [lx]) (by
          change _ :: project bs x = _ :: project bs (zero bs.length)
          rw [e])
        simpa [dot] using h)
      have hb : b = false → c = false := by
        rintro rfl
        have h := test (true::zero bs.length) (by simp) rfl
        simpa [dot,dot_zero_right] using h
      cases b <;> cases c <;> simp [weight] at tl hb ⊢ <;> omega

def code (δ : Nat) (u : Bits) := encode (7936*δ) (seed δ) u

theorem code_length (len : u.length = 256*δ) : (code δ u).length = 8192*δ := by
  rw [code,encode_length,len]; omega

theorem code_zero (δ : Nat) : code δ (zero (256*δ)) = zero (8192*δ) := by
  rw [code,encode,product_zero,zero,zero,zero,List.replicate_append_replicate]
  congr 1
  omega

theorem code_add (δ : Nat) (same : x.length = y.length) :
    code δ (add x y) = add (code δ x) (code δ y) := encode_add _ same _

/-- Every assignment to up to 4δ of the 8192δ coordinates extends
to a codeword. A missing row would give a short dual vector. -/
theorem project_onto (pos : 1 ≤ δ) (len : mask.length = 8192*δ) (few : weight mask ≤ 4*δ)
    (width : x.length = 8192*δ) :
    ∃ u : Bits, u.length = 256*δ ∧ project mask x = project mask (code δ u) := by
  let S (x : Bits) := ∃ u : Bits, u.length = 256*δ ∧ project mask x = project mask (code δ u)
  have empty : S (zero (8192*δ)) := ⟨zero _,zero_length _,by rw [code_zero]⟩
  have closed (a b : Bits) (_ : a.length = 8192*δ) (_ : b.length = 8192*δ)
      (ha : S a) (hb : S b) : S (add a b) := by
    obtain ⟨u,hu,e⟩ := ha
    obtain ⟨v,hv,f⟩ := hb
    have eq := hu.trans hv.symm
    exact ⟨add u v,(add_length eq).trans hu,by rw [code_add _ eq,project_add,e,f,project_add]⟩
  apply Classical.byContradiction
  intro miss
  obtain ⟨w,lw,nz,orth⟩ := separator _ S empty closed x width miss
  have high := dual_weight pos lw nz (fun u lu => orth (code δ u) (code_length lu) ⟨u,lu,rfl⟩)
  have low := project_sparse (lw.trans len.symm) (by
    intro v lv hv
    exact orth v (lv.trans len) ⟨zero _,zero_length _,by rw [hv,len,code_zero]⟩)
  omega

theorem far (pos : 1 ≤ δ) (lu : u.length = 256*δ) (lv : v.length = 256*δ)
    (ne : u ≠ v) : 8192*δ/3 < weight (add (code δ u) (code δ v)) := by
  have eq := lu.trans lv.symm
  rw [← code_add _ eq]
  exact primal pos ((add_length eq).trans lu) (add_ne eq ne)

private theorem project_close (lx : x.length = mask.length) (ly : y.length = mask.length)
    (eq : project mask x = project mask y) :
    weight (add x y) + weight mask ≤ mask.length := by
  induction mask generalizing x y with
  | nil => simp [List.length_eq_zero_iff.mp lx,List.length_eq_zero_iff.mp ly,weight,add]
  | cons b bs ih =>
    cases x with
    | nil => contradiction
    | cons c cs =>
      cases y with
      | nil => contradiction
      | cons d ds =>
        change (b && c) :: project bs cs = (b && d) :: project bs ds at eq
        obtain ⟨head,tail⟩ := List.cons.inj eq
        have h := ih (by simpa using lx : cs.length = bs.length)
          (by simpa using ly : ds.length = bs.length) tail
        change weight ((c ^^ d) :: add cs ds) + weight (b::bs) ≤ _
        cases b <;> cases c <;> cases d <;> simp [weight] at head h ⊢ <;> omega

/-- Omitting any set of at most H/3 coordinates leaves the
projection injective. -/
theorem project_inj (pos : 1 ≤ δ) (len : mask.length = 8192*δ)
    (few : mask.length - weight mask ≤ 8192*δ/3)
    (lu : u.length = 256*δ) (lv : v.length = 256*δ)
    (eq : project mask (code δ u) = project mask (code δ v)) : u = v := by
  apply Classical.byContradiction
  intro ne
  have hi := far pos lu lv ne
  have lo := project_close ((code_length lu).trans len.symm) ((code_length lv).trans len.symm) eq
  omega

#print axioms dual_weight
#print axioms project_onto
#print axioms project_inj

private def pull (bits : List (Bits → Bool)) (f : Bits → Bits) :=
  bits.map fun b x => b (f x)

/-- Coordinates not fixed by a projection. -/
private def omitted : Bits → List (Bits → Bool)
  | [] => []
  | true::bs => pull (omitted bs) List.tail
  | false::bs => (fun s => s.headD false) :: pull (omitted bs) List.tail

private theorem omitted_len (mask : Bits) :
    (omitted mask).length + weight mask = mask.length := by
  induction mask with
  | nil => rfl
  | cons b mask ih =>
    cases b <;> simp [omitted,pull,weight] at ih ⊢ <;> omega

open SingleGuard (distance)

private theorem cons_distance (b : Bits → Bool) (bs : List (Bits → Bool)) (u v : Bits) :
    distance (b::bs) u v = (if b u then (if b v then 0 else 1) else (if b v then 1 else 0))
      + distance bs u v := by rfl

private theorem pull_distance (bits : List (Bits → Bool)) (f : Bits → Bits) (u v : Bits) :
    distance (pull bits f) u v = distance bits (f u) (f v) := by
  induction bits with
  | nil => rfl
  | cons b bits ih =>
    rw [show pull (b :: bits) f = (fun x => b (f x)) :: pull bits f from rfl]
    rw [cons_distance,cons_distance b,ih]

private theorem agree_distance (lx : x.length = mask.length) (ly : y.length = mask.length)
    (eq : project mask x = project mask y) :
    weight (add x y) = distance (omitted mask) x y := by
  induction mask generalizing x y with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp lx
    obtain rfl := List.length_eq_zero_iff.mp ly
    rfl
  | cons b bs ih =>
    cases x with
    | nil => contradiction
    | cons c cs =>
      cases y with
      | nil => contradiction
      | cons d ds =>
        change (b && c) :: project bs cs = (b && d) :: project bs ds at eq
        obtain ⟨head,tail⟩ := List.cons.inj eq
        have h := ih (by simpa using lx : cs.length = bs.length)
          (by simpa using ly : ds.length = bs.length) tail
        change weight ((c ^^ d) :: add cs ds) = _
        cases b
        · rw [omitted,cons_distance,pull_distance]
          cases c <;> cases d <;> simp [weight] at head h ⊢ <;> omega
        · rw [omitted,pull_distance]
          cases c <;> cases d <;> simp [weight] at head h ⊢ <;> omega

/-- The messages giving a particular assignment on the selected bits. -/
def fiber (δ : Nat) (mask x : Bits) :=
  (entries (256*δ)).filter fun u => decide (project mask (code δ u) = project mask x)

theorem fiber_mem : u ∈ fiber δ mask x ↔
    u.length = 256*δ ∧ project mask (code δ u) = project mask x := by
  simp [fiber,entries_mem]

/-- A fiber has at most seven messages if the omitted coordinates
occupy at most 7/12 of the block, in particular at the larger side
of a selector split. -/
theorem fiber_small (pos : 1 ≤ δ) (len : mask.length = 8192*δ)
    (short : 12*(mask.length - weight mask) ≤ 7*(8192*δ)) (x : Bits) :
    (fiber δ mask x).length < 8 := by
  apply SingleGuard.plotkin (fiber δ mask x) (pull (omitted mask) (code δ))
    (d := 8192*δ/3+1) (H := 8192*δ) ((entries_unique _).filter _) (by omega)
  · rw [pull,List.length_map]
    have := omitted_len mask
    omega
  intro u hu v hv ne
  obtain ⟨lu,eq⟩ := fiber_mem.mp hu
  obtain ⟨lv,eq'⟩ := fiber_mem.mp hv
  rw [pull_distance,← agree_distance ((code_length lu).trans len.symm)
      ((code_length lv).trans len.symm) (eq.trans eq'.symm)]
  exact far pos lu lv ne

#print axioms fiber_small


/-- `N` counts the instance size before adding two. This equals
`ceil(log₂(N+2))+6` including the case of an exact power of two. -/
def radius (N : Nat) := (N+1).log2 + 7

theorem radius_spec (N : Nat) :
    6 ≤ radius N ∧ N+1 < 2^radius N ∧ 2^radius N ≤ 128*(N+1) := by
  have h := Nat.lt_log2_self (n := N+1)
  have hh := Nat.log2_self_le (by omega : N+1 ≠ 0)
  unfold radius
  rw [Nat.pow_add] at h ⊢
  omega

/-- Number of seed/message pairs in exhaustive primal and dual distance checks. -/
def trials (δ : Nat) := (entries (8192*δ)).length *
    ((entries (256*δ)).length + (entries (7936*δ)).length)

private theorem double_square {k x a b c : Nat} (h : a ≤ x^k) (i : b ≤ a) (j : c ≤ a) :
    a*(b+c) ≤ 2 * x^(k+k) := by
  rw [Nat.pow_add,Nat.two_mul,← Nat.mul_add]
  exact Nat.mul_le_mul h (Nat.add_le_add (Nat.le_trans i h) (Nat.le_trans j h))

theorem trial_bound (N : Nat) : trials (radius N) ≤ 2 * (128*(N+1))^16384 := by
  simp only [trials,entries_length]
  have a := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 256*radius N ≤ 8192*radius N)
  have b := Nat.pow_le_pow_right (by decide : 0<2) (by omega : 7936*radius N ≤ 8192*radius N)
  have c : 2^(8192*radius N) ≤ (128*(N+1))^8192 := by
    rw [Nat.mul_comm 8192,Nat.pow_mul]
    exact Nat.pow_le_pow_left (radius_spec N).2.2 8192
  have bound := double_square (k := 8192) (x := 128*(N+1))
    (a := 2^(8192*radius N)) (b := 2^(256*radius N)) (c := 2^(7936*radius N)) c a b
  rw [show 8192+8192=16384 by rfl] at bound
  exact bound

end Risp.HandlerGroup.SizeChange.ROBDD.Exact.SelectCode
