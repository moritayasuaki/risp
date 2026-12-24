import HandlerSCTSelectSyntax
import HandlerSCTSelectNumbers
import HandlerSCTSelectBridge

/-! Bit-stack programs for the exhaustive selector code search. All
enumerations require a bound on their output cardinality. -/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Machine
open SingleTime

variable {I : Type} {x : I → Bits} {u s : I → Bits} {δ m n : I → Nat}

private theorem word_size (u : Bits) : (bits u).length = 3*u.length := by
  induction u with
  | nil => rfl
  | cons b bs ih => simp [ih,Nat.mul_succ]; omega

private def dotStep (r : Bool × Bits) (b : Bool) : Bool × Bits :=
  (r.1 ^^ (b && r.2.headD false),r.2.tail)

private theorem dot_fold (u : Bits) (a : Bool) (s : Bits) :
    (u.foldl dotStep (a,s)).1 = (a ^^ SelectCode.dot u s) := by
  induction u generalizing a s with
  | nil => simp [SelectCode.dot]
  | cons b bs ih => simp [dotStep,ih,SelectCode.dot]

theorem Build.dot (a : Build x u) (b : Build x s) :
    Build x (fun i => SelectCode.dot (u i) (s i)) := by
  have init := (Build.const x false).pair b
  have bound := accum a init (fun _ => dotStep) (Small.const x 0) (by
    intro i r t _
    rcases r with ⟨a,l⟩
    simp [dotStep,word_size]
    omega)
  refine (Build.fst (a.foldl init (fun _ => dotStep) ?_ bound)).eq ?_
  · have h := Build.extra (y := fun j : (I × (Bool × Bits)) × Bool => x j.1.1)
      (Build.read fun j => (j.1.2,j.2))
    exact (h.fst.fst.xor (h.snd.and (h.fst.snd.hd false))).pair h.fst.snd.tl
  intro i
  simp [dot_fold]


private def doubleWords (r : List Bits) :=
  r.map (false :: ·) ++ r.map (true :: ·)

private theorem words_fold {α : Type} (ls : List α) (n : Nat) :
    ls.foldl (fun t _ => doubleWords t) (SelectCode.entries n) =
      SelectCode.entries (n + ls.length) := by
  induction ls generalizing n with
  | nil => rfl
  | cons a ls ih =>
    rw [List.foldl_cons]
    change ls.foldl _ (SelectCode.entries (n+1)) = _
    rw [ih,List.length_cons,show n+1+ls.length = n + (ls.length+1) by omega]

theorem entries_size (n : Nat) :
    (bits (SelectCode.entries n)).length = 2^n * (6*n+1) := by
  have len (xs : List Bits) (h : ∀ x ∈ xs, x.length = n) :
      (bits xs).length = xs.length * (6*n+1) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have p := h x List.mem_cons_self
      have q := ih (fun y m => h y (List.mem_cons_of_mem _ m))
      rw [bits_cons,frame_length,word_size,p,q,List.length_cons,Nat.succ_mul xs.length]
      omega
  rw [len _ (fun _ m => SelectCode.entries_mem.mp m),SelectCode.entries_length]

private theorem extendWords (b : Bool) : Fast (fun t : Bits => b :: t) :=
  (Build.const _ b).cons (Build.read fun t => t)

theorem Build.entriesOf {α : Type} [Wire α] {f : I → List α} (clock : Build x f)
    (cap : Small x (fun i => 2^(f i).length)) :
    Build x (fun i => SelectCode.entries (f i).length) := by
  let op := fun (_ : I) (ts : List Bits) (_ : α) => doubleWords ts
  have init := Build.const x (SelectCode.entries 0)
  have lim : Acc x f (fun _ => SelectCode.entries 0) op := by
    have l := clock.size
    obtain ⟨p,h⟩ := cap.mul (((Small.const x 6).mul l).add (Small.const x 1))
    refine ⟨p,fun i u v e => ?_⟩
    have size : u.length ≤ (f i).length := by rw [e,List.length_append]; omega
    simp only [op,words_fold,Nat.zero_add,entries_size]
    exact Nat.le_trans (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) size)
      (Nat.add_le_add_right (Nat.mul_le_mul_left 6 (Nat.le_trans size (length_le _))) _)) (h i)
  refine (clock.foldl init op ?_ lim).eq ?_
  · have h := Build.extra (y := fun j : (I × List Bits) × α => x j.1.1)
      (Build.read fun j => (j.1.2,j.2))
    exact (h.fst.map (extendWords false)).append (h.fst.map (extendWords true))
  intro i
  simp only [op,words_fold,Nat.zero_add]


private theorem product_cons (u s : Bits) (n : Nat) :
    SelectCode.product s u (n+1) =
      SelectCode.dot u s :: SelectCode.product s.tail u n := by
  have tail : s.tail = s.drop 1 := by cases s <;> rfl
  rw [SelectCode.product,SelectCode.product,List.range_succ_eq_map,List.map_cons,List.map_map,
    List.drop_zero,tail]
  congr 1
  exact List.map_congr_left (fun j _ => by simp)

private def productStep (u : Bits) (r : Bits × Bits) : Bits × Bits :=
  (r.1.tail,r.2 ++ [SelectCode.dot u r.1])

private theorem product_fold {α : Type} (l : List α) (s u r : Bits) :
    (l.foldl (fun t _ => productStep u t) (s,r)).2 =
      r ++ SelectCode.product s u l.length := by
  induction l generalizing s r with
  | nil => simp [SelectCode.product]
  | cons a l ih =>
    rw [List.foldl_cons,productStep,ih,List.length_cons,product_cons,List.append_assoc]
    rfl

theorem Build.productOf {α : Type} [Wire α] {f : I → List α} (a : Build x s)
    (b : Build x u) (clock : Build x f) :
    Build x (fun i => SelectCode.product (s i) (u i) (f i).length) := by
  let op := fun (i : I) (t : Bits × Bits) (_ : α) => productStep (u i) t
  have init := a.pair (Build.const _ ([] : Bits))
  have lim := accum clock init op (Small.const x 3) (by
    rintro i ⟨l,r⟩ t _
    simp [op,productStep,word_size]; omega)
  refine (clock.foldl init op ?_ lim).snd.eq ?_
  · have h := Build.extra (y := fun j : (I × (Bits × Bits)) × α => x j.1.1)
      (Build.read fun j => (j.1.2,j.2))
    have env := (b.reindex (fun j : (I × (Bits × Bits)) × α => j.1.1)).keep
      (fun j => bits (j.1.2,j.2))
    exact h.fst.fst.tl.pair
      (h.fst.snd.append ((env.dot h.fst.fst).cons (Build.const _ [])))
  intro i
  simp [op,product_fold]


theorem Build.weight (a : Build x u) : Build x (fun i => SelectCode.weight (u i)) := by
  refine (a.countEach (p := fun _ t => t) (mapperEl _ _)).eq ?_
  intro i
  simp [SelectCode.weight,List.count_eq_countP]

private theorem flags_iter (m : Nat) (r : Bits) :
    iterate (true :: ·) m r = List.replicate m true ++ r := by
  induction m generalizing r with
  | zero => rfl
  | succ n ih => rw [iterate,ih,← List.replicate_append_replicate,List.append_assoc]; rfl

private theorem flags (clock : Build x m) : Build x (fun i => List.replicate (m i) true) := by
  have init := Build.const x ([] : Bits)
  have bound (i : I) (j : Nat) (e : j ≤ m i) :
      (bits (iterate (true :: ·) j ([] : Bits))).length ≤
      (Poly.mul (.num 3) .arg).atN (bits (m i,([] : Bits))).length := by
    simp [flags_iter,word_size,Poly.atN]
    omega
  exact (init.iter clock _ (extendWords true) _ bound).eq (fun i => by simp [flags_iter])

theorem Build.entries (b : Build x m) (cap : Small x (fun i => 2^m i)) :
    Build x (fun i => SelectCode.entries (m i)) :=
  ((flags b).entriesOf (by simpa using cap)).eq (fun i => by simp)

theorem Build.product (a : Build x s) (b : Build x u) (clock : Build x m) :
    Build x (fun i => SelectCode.product (s i) (u i) (m i)) :=
  (a.productOf b (flags clock)).eq (fun i => by simp)

theorem Build.encode (a : Build x m) (b : Build x s) (c : Build x u) :
    Build x (fun i => SelectCode.encode (m i) (s i) (u i)) :=
  c.append (b.product c a)


private theorem nonzeroWord (a : Build x u) :
    Build x (fun i => decide (true ∈ u i)) := by
  refine (a.anyEach (p := fun _ t => t) (mapperEl _ _)).eq ?_
  intro i
  rw [Bool.eq_iff_iff]
  simp

/-- Compare with a rational threshold by clearing the positive denominator. -/
theorem Build.rejectsDiv {k d : I → Nat} (kk : Build x k) (mm : Build x m)
    (dd : Build x d) (q : Nat) (pos : 0 < q) (ss : Build x s)
    (cap : Small x (fun i => 2^k i)) :
    Build x (fun i => SelectCode.rejects (k i) (m i) (d i/q) (s i)) := by
  let words := fun i => SelectCode.entries (k i)
  let test := fun i u => decide (true ∈ u ∧
    SelectCode.weight (SelectCode.encode (m i) (s i) u) ≤ d i/q)
  have predicate : Mapper x words test := by
    have u := mapperEl x words
    have enc := Build.encode (mm.outer words) (ss.outer words) u
    have check := Build.le (Build.mul (Build.weight enc) (Build.const _ q)) (dd.outer words)
    refine (Build.and (nonzeroWord u) check).eq ?_
    intro i
    rw [Bool.eq_iff_iff]
    simp only [test,Bool.and_eq_true,decide_eq_true_eq,Nat.le_div_iff_mul_le pos]
  refine ((kk.entries cap).anyEach (p := test) predicate).eq ?_
  intro i
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true,SelectCode.rejects,SelectCode.failure,
    List.find?_isSome,test]

theorem Build.okSeed (h : Build x δ) (cap : Small x (fun i => 2^(8192*δ i))) (ss : Build x s) :
    Build x (fun i => SelectCode.ok (δ i) (s i)) := by
  have small (c : Nat) (le : c ≤ 8192) : Small x (fun i => 2^(c*δ i)) :=
    cap.mono (fun _ => Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ le))
  have mul (c : Nat) := (Build.const x c).mul h
  have p := (mul 256).rejectsDiv (mul 7936) (mul 8192) 3 (by decide) ss (small 256 (by decide))
  have q := (mul 7936).rejectsDiv (mul 256) (mul 4) 1 (by decide) ss (small 7936 (by decide))
  exact (p.or q).not.eq (fun i => by simp only [Nat.div_one,SelectCode.ok])


theorem Small.member {α : Type} [Wire α] (a : Small x m) (f : I → List α) :
    Small (fun j : Member f => frame (x j.val.1) (bits j.val.2)) (fun j => m j.val.1) := by
  obtain ⟨p,h⟩ := a
  refine ⟨p,fun j => Nat.le_trans (h _) (p.mono ?_)⟩
  rw [frame_length]
  omega

/-- The first satisfactory seed in the original enumeration order,
including the stated empty default if the enumeration has no success. -/
theorem Build.seed (h : Build x δ) (cap : Small x (fun i => 2^(8192*δ i))) :
    Build x (fun i => SelectCode.seed (δ i)) := by
  let words := fun i => SelectCode.entries (8192*δ i)
  have enum : Build x words := ((Build.const x 8192).mul h).entries cap
  have test : Mapper x words (fun i => SelectCode.ok (δ i)) :=
    Build.okSeed (h.outer words) (cap.member words) (mapperEl x words)
  refine ((enum.filterEach test).hd []).eq ?_
  intro i
  rw [List.headD_eq_head?_getD,List.head?_filter]
  rfl

theorem Build.code (h : Build x δ) (cap : Small x (fun i => 2^(8192*δ i))) (a : Build x u) :
    Build x (fun i => SelectCode.code (δ i) (u i)) :=
  ((Build.const x 7936).mul h).encode (h.seed cap) a

def wordTable (δ : Nat) := (SelectCode.entries (256*δ)).map (SelectCode.code δ)

/-- The selector words as Boolean matrices, before attaching variable names. -/
theorem Build.wordTable (h : Build x δ) (cap : Small x (fun i => 2^(8192*δ i))) :
    Build x (fun i => Machine.wordTable (δ i)) := by
  let words := fun i => SelectCode.entries (256*δ i)
  have enum : Build x words := ((Build.const x 256).mul h).entries
    (cap.mono (fun _ => Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (by decide))))
  have seed := h.seed cap
  have width := (Build.const x 7936).mul h
  exact enum.mapEach (g := fun i => SelectCode.code (δ i))
    (Build.encode (width.outer words) (seed.outer words) (mapperEl x words))


theorem wordTable_eq (τ : List Var) (δ : Nat) :
    (wordTable δ).map (bindBits τ) = codeWords τ δ := by
  simp only [wordTable,List.map_map,codeWords,Function.comp_def]

private theorem fixedPower (a : Small x m) (k : Nat) : Small x (fun i => (m i)^k) := by
  induction k with
  | zero => exact Small.const x 1
  | succ k ih => simpa only [Nat.pow_succ] using ih.mul a

/-- For the concrete logarithmic radius, the trial-list hypothesis
follows from the length bound for the unary forest size. -/
theorem Small.selectRadius (a : Small x m) :
    Small x (fun i => 2^(8192*SelectCode.radius (m i))) := by
  have cap : Small x (fun i => 2^SelectCode.radius (m i)) :=
    ((Small.const x 128).mul (a.add (Small.const x 1))).mono
      (fun i => (SelectCode.radius_spec (m i)).2.2)
  apply (fixedPower cap 8192).mono
  intro i
  rw [Nat.mul_comm 8192,Nat.pow_mul]
  exact Nat.le_refl _


theorem Build.selectRadius (a : Build x m) :
    Build x (fun i => SelectCode.radius (m i)) :=
  (a.add (Build.const _ 1)).log2.add (Build.const _ 7)

theorem Build.radiusWords (a : Build x m) :
    Build x (fun i => Machine.wordTable (SelectCode.radius (m i))) := by
  have size : Small x m := a.size.mono (fun i => by simp)
  exact a.selectRadius.wordTable size.selectRadius

#print axioms Build.entries
#print axioms Build.dot
#print axioms Build.product
#print axioms Build.seed
#print axioms Build.wordTable
#print axioms Build.radiusWords
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Machine
