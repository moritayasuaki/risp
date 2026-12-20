import Std

/-!
Recompress adjacent letters whose colors run from true to false.
Such pairs cannot overlap. Even codes denote untouched letters, and
odd codes identify pairs with a reversible square-based encoding.
-/
namespace Risp.HandlerGroup.Recompress

def packPair (a b : Nat) := 2 * ((a+b) * (a+b) + a) + 1

def unpackPair (k : Nat) : List Nat :=
  if k % 2 == 0 then [k / 2]
  else
    let t := k / 2
    let r := t.sqrt
    let a := t - r*r
    [a, r-a]

theorem pair_size (a : Nat) : (unpackPair a).length ≤ 2 := by
  unfold unpackPair
  split <;> simp

private theorem root (a b : Nat) :
    ((a+b) * (a+b) + a).sqrt = a+b := by
  let t := (a+b) * (a+b) + a
  have low := Nat.sqrt_le t
  have high := Nat.lt_succ_sqrt t
  change t.sqrt = a+b
  have bound : t < (a+b+1)*(a+b+1) := by
    simp only [t, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega
  apply Nat.le_antisymm
  · apply Classical.byContradiction
    intro h
    exact (Nat.not_le_of_lt bound) (Nat.le_trans (Nat.mul_le_mul (Nat.lt_of_not_ge h)
      (Nat.lt_of_not_ge h)) low)
  · apply Classical.byContradiction
    intro h
    have below : t.sqrt + 1 ≤ a + b := Nat.lt_of_not_ge h
    exact (Nat.not_le_of_lt high) (Nat.le_trans (Nat.mul_le_mul below below) (Nat.le_add_right _ _))

@[simp] private theorem single (a : Nat) : unpackPair (2*a) = [a] := by
  simp [unpackPair]

@[simp] theorem double (a b : Nat) : unpackPair (packPair a b) = [a,b] := by
  simp only [packPair, unpackPair, show ∀ n : Nat, (2*n+1)%2 = 1 by omega,
    show ∀ n : Nat, (2*n+1)/2 = n by omega, root]
  simp

def compress (color : Nat → Bool) : List Nat → List Nat
  | [] => []
  | [a] => [2*a]
  | a :: b :: tail =>
    if color a && !color b then packPair a b :: compress color tail
    else 2*a :: compress color (b :: tail)

theorem decompress_pairs (c : Nat → Bool) (x : List Nat) :
    (compress c x).flatMap unpackPair = x := by
  fun_induction compress c x <;> simp_all

theorem compress_append (c : Nat → Bool) (x y : List Nat)
    (safe : ¬ (x.getLast?.map c = some true ∧ y.head?.map c = some false)) :
    compress c (x ++ y) = compress c x ++ compress c y := by
  fun_induction compress c x with
  | case1 => rfl
  | case2 a =>
    cases y with
    | nil => rfl
    | cons b ys =>
      have diff : ¬ (c a && !c b) = true := by simpa using safe
      rw [List.cons_append, List.nil_append, compress, if_neg diff]
      rfl
  | case3 a b xs ok ih =>
    rw [List.cons_append, List.cons_append, compress, if_pos ok]
    rw [ih]
    · rfl
    · cases xs with
      | nil => simp
      | cons => simpa only [List.getLast?_cons_cons] using safe
  | case4 a b xs bad ih =>
    rw [List.cons_append, List.cons_append, compress, if_neg bad]
    rw [← List.cons_append, ih (by simpa only [List.getLast?_cons_cons] using safe)]
    rfl

def edges : List Nat → List (Nat × Nat)
  | a :: b :: tail => (a,b) :: edges (b :: tail)
  | _ => []

theorem compress_length (c : Nat → Bool) (x : List Nat) :
    (compress c x).length + ((edges x).filter (fun p => c p.1 && !(c p.2))).length = x.length := by
  fun_induction compress c x with
  | case1 => rfl
  | case2 => rfl
  | case3 a b xs ok ih =>
    have cb : c b = false := by simpa using (Bool.and_eq_true_iff.mp ok).2
    have skip : ((edges (b :: xs)).filter (fun p => c p.1 && !(c p.2))) =
        ((edges xs).filter (fun p => c p.1 && !(c p.2))) := by
      cases xs with
      | nil => rfl
      | cons d ds => rw [edges, List.filter_cons]; simp [cb]
    rw [edges, List.filter_cons, if_pos ok, skip]
    simp only [List.length_cons]
    omega
  | case4 a b xs bad ih =>
    rw [edges, List.filter_cons, if_neg bad]
    simp only [List.length_cons] at *
    omega


/-! Conditional expectations, scaled by four to avoid fractions.
For distinct endpoints, each unset color supplies one of the two
possible choices. Once set, the factor is either zero or two. -/
private abbrev PartialColor := Nat → Option Bool
private abbrev Edge := Nat × Nat

private def factor (v : Bool) : Option Bool → Nat
  | none => 1
  | some b => if v == b then 2 else 0

private def weight (d : PartialColor) (p : Edge) : Nat :=
  if p.1 == p.2 then 0 else factor true (d p.1) * factor false (d p.2)

private def total (d : PartialColor) (es : List Edge) : Nat :=
  (es.map (weight d)).sum

private def paint (d : PartialColor) (i : Nat) (b : Bool) : PartialColor :=
  fun j => if i = j ∧ d j = none then some b else d j

private theorem split_weight (d : PartialColor) (i : Nat) (p : Edge) :
    weight (paint d i true) p + weight (paint d i false) p = 2 * weight d p := by
  obtain ⟨x,y⟩ := p
  by_cases eq : x = y
  · simp [weight,eq]
  simp only [weight, beq_eq_false_iff_ne.mpr eq, Bool.false_eq_true, ↓reduceIte, paint]
  by_cases a : i = x
  · subst i
    cases d x <;> simp [eq, factor, Nat.two_mul]
  · by_cases b : i = y
    · subst i
      cases d y <;> simp [a, factor, Nat.two_mul, Nat.mul_two]
    · simp [a, b, Nat.two_mul]

private theorem split_total (d : PartialColor) (i : Nat) (es : List Edge) :
    total (paint d i true) es + total (paint d i false) es = 2 * total d es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    have step := split_weight d i e
    simp only [total, List.map_cons, List.sum_cons] at ih ⊢
    omega

private theorem initial_total (es : List Edge) :
    total (fun _ => none) es = (es.filter (fun p => p.1 != p.2)).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    by_cases h : e.1 = e.2 <;> simp [weight, h, factor, Nat.add_comm]

private theorem final_total (c : Nat → Bool) (es : List Edge) :
    total (fun i => some (c i)) es =
      4 * (es.filter (fun p => c p.1 && !(c p.2))).length := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [total,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    by_cases h : e.1 = e.2
    · simp [weight,h]
    · cases hx : c e.1 <;> cases hy : c e.2 <;> simp [weight, h, hx, hy, factor, Nat.add_comm, Nat.mul_add]


private theorem fill (es : List Edge) (vs : List Nat) (d : PartialColor) :
    ∃ k : PartialColor, total d es ≤ total k es ∧
      ∀ j, (j ∈ vs ∨ d j ≠ none) → k j ≠ none := by
  induction vs generalizing d with
  | nil => exact ⟨d, Nat.le_refl _, fun _ a => a.resolve_left (by simp)⟩
  | cons i vs ih =>
    have avg := split_total d i es
    obtain ⟨b,h⟩ : ∃ b, total d es ≤ total (paint d i b) es := by
      by_cases hi : total d es ≤ total (paint d i true) es
      · exact ⟨true,hi⟩
      · exact ⟨false,by omega⟩
    obtain ⟨k,hk,all⟩ := ih (paint d i b)
    refine ⟨k, Nat.le_trans h hk, fun j hj => all j ?_⟩
    rcases hj with hj|hj
    · rcases List.mem_cons.mp hj with rfl | inVs
      · right
        cases h : d j <;> simp [paint,h]
      · exact .inl inVs
    · right
      simp [paint,hj]

/-- Some coloring compresses at least a quarter of all unequal neighbors.
The argument applies to a multiset of edges pooled across many words. -/
theorem chooseColor (es : List (Nat × Nat)) : ∃ c : Nat → Bool,
    (es.filter (fun p => p.1 != p.2)).length ≤
      4 * (es.filter (fun p => c p.1 && !(c p.2))).length := by
  obtain ⟨d,bound,all⟩ := fill es (es.map Prod.fst ++ es.map Prod.snd) (fun _ => none)
  let c := fun i => (d i).getD false
  have agree : ∀ i ∈ es.map Prod.fst ++ es.map Prod.snd, d i = some (c i) := by
    intro i mem
    have some := all i (.inl mem)
    cases h : d i
    · contradiction
    · simp [c,h]
  have same : total d es = total (fun i => some (c i)) es := by
    apply congrArg List.sum
    refine List.map_congr_left fun e mem => ?_
    rw [weight, weight, agree _ (List.mem_append_left _ (List.mem_map_of_mem mem)),
      agree _ (List.mem_append_right _ (List.mem_map_of_mem mem))]
  rw [initial_total,same,final_total] at bound
  exact ⟨c,bound⟩

#print axioms chooseColor
#print axioms decompress_pairs
#print axioms compress_append
#print axioms compress_length

end Risp.HandlerGroup.Recompress
