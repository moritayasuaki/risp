import HandlerSCTSubstitute

/-!
Physical ROBDD levels are a permutation of logical output slots.
The two lookup tables are sparse, so a distant slot does not force
allocation of all smaller indices. Each slot keeps its arc order.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD

private def levels (xs : List Nat) := xs.mergeSort (· ≤ ·)

private def index : List Nat → List Nat → Std.HashMap Nat Nat
  | x :: xs, y :: ys => (index xs ys).insert x y
  | _, _ => ∅

private theorem indexed {xs ys : List Nat} {i x y : Nat} (nd : xs.Nodup)
    (hx : xs[i]? = some x) (hy : ys[i]? = some y) : (index xs ys).getD x x = y := by
  induction xs generalizing ys i with
  | nil => simp at hx
  | cons a xs ih =>
    cases ys with
    | nil => simp at hy
    | cons b ys =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      simp only [index,Std.HashMap.getD_insert,beq_iff_eq]
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero,Option.some.injEq] at hx hy
        rw [if_pos hx,hy]
      | succ i =>
        have ne : a ≠ x := fun e => fresh (e.symm ▸ List.mem_of_getElem? (i := i) (l := xs) hx)
        rw [if_neg ne]
        exact ih tail (i := i) hx hy

private theorem unchanged {xs : List Nat} (ys : List Nat) {i : Nat} (miss : i ∉ xs) :
    (index xs ys).getD i i = i := by
  induction xs generalizing ys with
  | nil => simp [index]
  | cons a xs ih =>
    cases ys with
    | nil => simp [index]
    | cons b ys =>
      simp only [index,Std.HashMap.getD_insert,beq_iff_eq]
      simp only [List.mem_cons,not_or] at miss
      rw [if_neg (Ne.symm miss.1)]
      exact ih ys miss.2

private theorem inverse {xs ys : List Nat} (perm : xs.Perm ys) (nd : xs.Nodup) (x : Nat) :
    let y := (index xs ys).getD x x
    (index ys xs).getD y y = x := by
  by_cases h : x ∈ xs
  · obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp h
    have bound : i < ys.length := perm.length_eq ▸ (List.getElem?_eq_some_iff.mp hit).choose
    have out := List.getElem?_eq_getElem bound
    dsimp only
    rw [indexed nd hit out]
    exact indexed (perm.nodup nd) out hit
  · dsimp only
    rw [unchanged ys h]
    exact unchanged xs (fun mem => h (perm.mem_iff.mpr mem))

private theorem distinct (xs : List Nat) : xs.eraseDups.Nodup := by
  match xs with
  | [] => simp
  | x :: rest =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups],distinct _⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

structure Layout where
  private mk ::
  slots : List Nat
  private forward : Std.HashMap Nat Nat
  private backward : Std.HashMap Nat Nat
  private once : slots.Nodup
  private fw : forward = index slots (levels slots)
  private bw : backward = index (levels slots) slots

namespace Layout

private def ofSlots (xs : List Nat) (nd : xs.Nodup) : Layout :=
  ⟨xs,index xs (levels xs),index (levels xs) xs,nd,rfl,rfl⟩

def natural : Layout := ofSlots [] .nil

/-- Place the first occurrence of each listed slot at the next listed
level in increasing order. All other levels remain unchanged. -/
def arrange (xs : List Nat) : Layout :=
  let slots := xs.eraseDups
  if slots = levels slots then natural else ofSlots slots (distinct xs)

instance : DecidableEq Layout := fun p q =>
  decidable_of_iff (p.slots = q.slots) (by
    constructor
    · rcases p with ⟨a,f,b,ha,e,h⟩
      rcases q with ⟨a',f',b',ha',e',h'⟩
      subst f b f' b'
      intro eq
      change a = a' at eq
      cases eq
      rfl
    · exact congrArg slots)

def encode (p : Layout) (i : Nat) : Nat :=
  match p.slots with
  | [] => i
  | _ :: _ => p.forward.getD i i

def decode (p : Layout) (i : Nat) : Nat :=
  match p.slots with
  | [] => i
  | _ :: _ => p.backward.getD i i

@[simp] theorem natural_encode (i : Nat) : natural.encode i = i := rfl
@[simp] theorem natural_decode (i : Nat) : natural.decode i = i := rfl

@[simp] theorem decode_encode (p : Layout) (i : Nat) : p.decode (p.encode i) = i := by
  unfold encode decode
  split
  · rfl
  · rw [p.fw,p.bw]
    exact inverse (List.mergeSort_perm _ _).symm p.once i

@[simp] theorem encode_decode (p : Layout) (i : Nat) : p.encode (p.decode i) = i := by
  unfold decode encode
  split
  · rfl
  · rw [p.fw,p.bw]
    have perm : (levels p.slots).Perm p.slots := List.mergeSort_perm _ _
    exact inverse perm (perm.symm.nodup p.once) i

/-- The requested order occupies the original sorted levels, even when
the requested levels are noncontiguous or repeat in the input. -/
theorem encode_at {xs : List Nat} {j i k : Nat}
    (slot : xs.eraseDups[j]? = some i)
    (level : (xs.eraseDups.mergeSort (· ≤ ·))[j]? = some k) :
    (arrange xs).encode i = k := by
  change (levels xs.eraseDups)[j]? = some k at level
  simp only [arrange]
  split
  · rename_i ordered
    rw [← ordered,slot] at level
    exact Option.some.inj level
  · have hit := indexed (distinct xs) slot level
    have ne : xs.eraseDups ≠ [] := fun nil => by simp [nil] at slot
    simp only [encode,ofSlots]
    split
    · contradiction
    · exact hit

theorem decode_at {xs : List Nat} {j i k : Nat}
    (slot : xs.eraseDups[j]? = some i)
    (level : (xs.eraseDups.mergeSort (· ≤ ·))[j]? = some k) :
    (arrange xs).decode k = i := by
  rw [← encode_at slot level,decode_encode]

/-- Slots outside the candidate retain their original numbers. -/
theorem encode_outside {xs : List Nat} {i : Nat} (miss : i ∉ xs) :
    (arrange xs).encode i = i := by
  simp only [arrange]
  split
  · rfl
  · simp only [encode,ofSlots]
    split
    · rfl
    · exact unchanged _ (fun hit => miss (List.mem_eraseDups.mp hit))

theorem decode_outside {xs : List Nat} {i : Nat} (miss : i ∉ xs) :
    (arrange xs).decode i = i := by
  have eq := (arrange xs).decode_encode i
  rwa [encode_outside miss] at eq

private def paired (n : Nat) :=
  (List.range n).flatMap fun i => [2+i,2+n+i]

/-- Interleave two consecutive blocks of n slots after slots 0 and 1.
Both members of each pair now test their arcs at adjacent levels. -/
def interleave (n : Nat) : Layout := arrange (paired n)

private theorem paired_perm (n : Nat) : (paired n).Perm (List.range' 2 (2*n)) := by
  have aux (xs : List Nat) : (xs.flatMap fun i => [2+i,2+n+i]).Perm
      (xs.map (2+·) ++ xs.map (2+n+·)) := by
    induction xs with
    | nil => exact .nil
    | cons a xs ih =>
      simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.map_cons]
      exact .cons _ ((List.Perm.cons _ ih).trans List.perm_middle.symm)
  have eq : List.range' 2 n ++ List.range' (2+n) n = List.range' 2 (2*n) := by
    simp [Nat.two_mul]
  rw [← eq,List.range'_eq_map_range,List.range'_eq_map_range]
  exact aux _

private theorem paired_once (n : Nat) : (paired n).eraseDups = paired n := by
  have aux {xs : List Nat} (h : xs.Nodup) : xs.eraseDups = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨miss,nd⟩ := List.nodup_cons.mp h
      rw [List.eraseDups_cons,List.filter_eq_self.mpr ?_,ih nd]
      rintro i hi
      simp [show i ≠ x from fun eq => miss (eq ▸ hi)]
  exact aux ((paired_perm n).symm.nodup (List.nodup_range' 1))

private theorem paired_levels (n : Nat) : (paired n).eraseDups.mergeSort (· ≤ ·) =
    List.range' 2 (2*n) := by
  rw [paired_once]
  apply List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun _ _ _ _ => Nat.le_antisymm)
  · simpa using (List.pairwise_mergeSort (le := fun a b : Nat => decide (a ≤ b))
      (by simp; omega) (by simp; omega) (paired n))
  · exact (List.pairwise_lt_range' 1).imp Nat.le_of_lt
  · exact (List.mergeSort_perm _ _).trans (paired_perm n)

private theorem paired_at {n i : Nat} (hi : i < n) :
    (paired n)[2*i]? = some (2+i) ∧ (paired n)[2*i+1]? = some (2+n+i) := by
  have aux (xs : List Nat) (j : Nat) (h : xs[j]? = some i) :
      (xs.flatMap fun k => [2+k,2+n+k])[2*j]? = some (2+i) ∧
      (xs.flatMap fun k => [2+k,2+n+k])[2*j+1]? = some (2+n+i) := by
    induction xs generalizing j with
    | nil => simp at h
    | cons a xs ih =>
      cases j with
      | zero =>
        cases Option.some.inj h
        exact ⟨rfl,rfl⟩
      | succ j =>
        rw [Nat.mul_succ]
        exact ih j h
  exact aux _ i (List.getElem?_range hi)

@[simp] theorem encode_first (n : Nat) : (interleave n).encode 0 = 0 := by
  apply encode_outside
  rw [(paired_perm n).mem_iff,List.mem_range']
  omega

@[simp] theorem encode_second (n : Nat) : (interleave n).encode 1 = 1 := by
  apply encode_outside
  rw [(paired_perm n).mem_iff,List.mem_range']
  omega

@[simp] theorem encode_left {n i : Nat} (hi : i < n) :
    (interleave n).encode (2+i) = 2+2*i := by
  apply encode_at (j := 2*i)
  · rw [paired_once]
    exact (paired_at hi).1
  · rw [paired_levels,List.getElem?_range' (by omega),Nat.one_mul]

@[simp] theorem encode_right {n i : Nat} (hi : i < n) :
    (interleave n).encode (2+n+i) = 3+2*i := by
  apply encode_at (j := 2*i+1)
  · rw [paired_once]
    exact (paired_at hi).2
  · rw [paired_levels,List.getElem?_range' (by omega),Nat.one_mul]
    congr 1
    omega

@[simp] theorem decode_first (n : Nat) : (interleave n).decode 0 = 0 := by
  simpa using (interleave n).decode_encode 0

@[simp] theorem decode_second (n : Nat) : (interleave n).decode 1 = 1 := by
  simpa using (interleave n).decode_encode 1

@[simp] theorem decode_left {n i : Nat} (hi : i < n) :
    (interleave n).decode (2+2*i) = 2+i := by
  rw [← encode_left hi,decode_encode]

@[simp] theorem decode_right {n i : Nat} (hi : i < n) :
    (interleave n).decode (3+2*i) = 2+n+i := by
  rw [← encode_right hi,decode_encode]

def pull (p : Layout) (f : Var → Bool) (x : Var) := f (p.decode x.1,x.2)

theorem surjective (p : Layout) (v : Var → Bool) : ∃ f, p.pull f = v := by
  refine ⟨fun x => v (p.encode x.1,x.2),?_⟩
  funext x
  simp [pull]

def relabel (p q : Layout) : Replacement where
  test x b := ROBDD.mk (q.encode (p.decode x.1),x.2) (.leaf (!b)) (.leaf b)
  value f x := f (q.encode (p.decode x.1),x.2)
  reduced _ _ := mk_reduced trivial trivial trivial trivial
  truth x b f := by
    rw [eval_mk]
    cases b <;> cases f (q.encode (p.decode x.1),x.2) <;> rfl

@[simp] theorem relabel_value (p q : Layout) (f : Var → Bool) :
    (p.relabel q).value (q.pull f) = p.pull f := by
  funext x
  simp [relabel,pull]

#print axioms decode_encode
#print axioms encode_decode
#print axioms encode_left
#print axioms encode_right
#print axioms relabel_value
end Layout
end Risp.HandlerGroup.SizeChange.ROBDD
