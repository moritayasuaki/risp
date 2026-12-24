import HandlerSCTSymbolic

/-!
Each command updates two adjacent flags together. A mask records which
commands have occurred, so there are 2^n incomparable paths. Independent
slot choices cannot factor any two paths into a single product.
-/
namespace Risp.HandlerGroup.SizeChange.Correlated
open Symbolic

private def flag (mask i : Nat) : Arc :=
  some (if mask.testBit (i/2) then 1 else i+2, false)

def graph (n mask : Nat) : Graph :=
  ⟨"f","f",some (0,true) :: some (1,false) :: (List.range (2*n)).map (flag mask)⟩

def base (n : Nat) : List Graph :=
  graph n 0 :: (List.range n).map (fun i => graph n (2^i))

private theorem lookup (n x i : Nat) (hi : i < 2*n) :
    (graph n x).arcs[i+2]? = some (flag x i) := by
  simp [graph,List.getElem?_range hi]

theorem union (n a b : Nat) :
    compose (graph n a) (graph n b) = graph n (a ||| b) := by
  have same : ((List.range (2*n)).map (flag b)).map (follow (graph n a).arcs) =
      (List.range (2*n)).map (flag (a ||| b)) := by
    rw [List.map_map]
    apply List.map_inj_left.mpr
    intro i hi
    cases h : b.testBit (i/2)
    · simp [flag,h,follow,lookup n a i (List.mem_range.mp hi)]
    · simp [flag,h,follow,graph]
  simp only [compose,graph,List.map_cons] at same ⊢
  rw [same]
  rfl

private theorem build (n x k : Nat) (le : k ≤ n) :
    graph n (x % 2^k) ∈ saturate (base n) := by
  induction k with
  | zero => simpa [Nat.mod_one] using (mem_saturate (base := base n) List.mem_cons_self)
  | succ k ih =>
    let next := if x.testBit k then 2^k else 0
    have split : x % 2^(k+1) = x % 2^k ||| next := by
      apply Nat.eq_of_testBit_eq
      intro i
      rcases Nat.lt_trichotomy i k with lt | rfl | gt
      · cases bit : x.testBit k <;> simp [Nat.testBit_mod_two_pow,lt,
          show i < k+1 by omega,next,bit,show k ≠ i by omega]
      · cases bit : x.testBit i <;> simp [Nat.testBit_mod_two_pow,next,bit]
      · cases bit : x.testBit k <;> simp [Nat.testBit_mod_two_pow,
          show ¬i < k+1 by omega,show ¬i < k by omega,next,bit,show k ≠ i by omega]
    rw [split,← union]
    refine saturate_closed _ (ih (by omega)) (mem_saturate ?_) rfl
    unfold next
    split
    · exact .tail _ (List.mem_map.mpr ⟨k,List.mem_range.mpr le,rfl⟩)
    · exact List.mem_cons_self

/-- The nonempty path closure consists of precisely the bounded masks. -/
theorem exact_masks (n : Nat) (g : Graph) :
    g ∈ saturate (base n) ↔ ∃ x, x < 2^n ∧ g = graph n x := by
  constructor
  · refine saturate_induction (base := base n)
      (P := fun h => ∃ x, x < 2^n ∧ h = graph n x) ?_ ?_ g
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · exact ⟨0,Nat.two_pow_pos _,rfl⟩
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp tail
        exact ⟨_,Nat.pow_lt_pow_right (by decide) (List.mem_range.mp hi),rfl⟩
    · rintro a b ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ _
      exact ⟨_,Nat.or_lt_two_pow hx hy,union n x y⟩
  · rintro ⟨x,hx,rfl⟩
    simpa only [Nat.mod_eq_of_lt hx] using build n x n (Nat.le_refl _)

theorem safe (n : Nat) : (saturate (base n)).all passes = true := by
  apply List.all_eq_true.mpr
  intro g hg
  obtain ⟨_,_,rfl⟩ := (exact_masks n g).mp hg
  simp [← Frontier.check_eq,Frontier.check,graph,Frontier.fixed]

private theorem by_bits {n x y : Nat} (hx : x < 2^n) (hy : y < 2^n)
    (bits : ∀ i < n, x.testBit i = y.testBit i) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact bits i hi
  · have le := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy le)]

theorem incomparable {n x y : Nat} (hx : x < 2^n) (hy : y < 2^n)
    (sub : Sub (graph n x) (graph n y)) : x = y := by
  apply by_bits hx hy
  intro i hi
  obtain ⟨_,hit,_⟩ := sub.arc (k := if x.testBit (2*i/2) then 1 else 2*i+2)
    (s := false) (lookup n x (2*i) (by omega))
  rw [lookup n y (2*i) (by omega)] at hit
  cases p : x.testBit i <;> cases q : y.testBit i <;>
    simp [flag,show 2*i/2 = i by omega,p,q] at hit ⊢

private theorem splice {ds : Domains} {xs ys : List Arc} {a : Arc} {i : Nat}
    (hx : Represents ds xs) (hy : Represents ds ys) (hit : ys[i]? = some a) :
    Represents ds (xs.set i a) := by
  induction ds generalizing xs ys i with
  | nil => cases xs <;> first | contradiction | simp [Represents]
  | cons d ds ih =>
    cases xs with
    | nil => contradiction
    | cons x xs =>
      cases ys with
      | nil => contradiction
      | cons y ys =>
        cases i with
        | zero =>
          cases hit
          exact ⟨hy.1,hx.2⟩
        | succ i => exact ⟨hx.1,ih hx.2 hy.2 (i := i) hit⟩

private theorem same_bit {x y j : Nat} (hit : flag x j = flag y j) :
    x.testBit (j/2) = y.testBit (j/2) := by
  cases p : x.testBit (j/2) <;> cases q : y.testBit (j/2) <;> simp [flag,p,q] at hit ⊢

/-- Mixing just the first slot of a pair must produce another valid
mask. The unmodified second slot forces the first one to stay the same. -/
theorem one_mask {n x y : Nat} {c : Cube} (valid : ∀ g, Holds c g → g ∈ saturate (base n))
    (hx : x < 2^n) (hy : y < 2^n) (left : Holds c (graph n x)) (right : Holds c (graph n y)) :
    x = y := by
  apply by_bits hx hy
  intro i hi
  let j := 2*i
  have hj : j+1 < 2*n := by unfold j; omega
  let g := graph n x
  let mix := {g with arcs := g.arcs.set (j+2) (flag y j)}
  have member := valid mix ⟨left.1,left.2.1,
    splice left.2.2 right.2.2 (lookup n y j (by omega))⟩
  obtain ⟨z,_,same⟩ := (exact_masks n mix).mp member
  have eq : (graph n x).arcs.set (j+2) (flag y j) = (graph n z).arcs := congrArg Graph.arcs same
  have inBounds : j+2 < (graph n x).arcs.length := by simp [graph]; omega
  have fst := List.getElem?_set_self (a := flag y j) inBounds
  rw [eq,lookup n z j (by omega)] at fst
  have snd := List.getElem?_set_ne (l := (graph n x).arcs) (a := flag y j)
    (show j+2 ≠ j+1+2 by omega)
  rw [eq,lookup n x _ hj,lookup n z _ hj] at snd
  have p := same_bit (Option.some.inj snd)
  have q := same_bit (Option.some.inj fst)
  rw [show (j+1)/2 = i by unfold j; omega] at p
  rw [show j/2 = i by unfold j; omega] at q
  exact p.symm.trans q

/-- Even overlapping or redundant collections of exact products
must store at least one cube for each possible mask. -/
theorem lower_bound {n : Nat} {cs : List Cube}
    (exactSet : ∀ g, Member cs g ↔ g ∈ saturate (base n)) :
    2^n ≤ cs.length := by
  classical
  let hit := fun c x => x < 2^n ∧ Holds c (graph n x)
  let pick := fun c => if h : ∃ x, hit c x then Classical.choose h else 0
  have all : List.range (2^n) ⊆ cs.map pick := by
    intro x hx
    have lt := List.mem_range.mp hx
    have path := (exact_masks n _).mpr ⟨x,lt,rfl⟩
    obtain ⟨c,hc,point⟩ := (exactSet _).mpr path
    have valid : ∀ g, Holds c g → g ∈ saturate (base n) :=
      fun g h => (exactSet g).mp ⟨c,hc,h⟩
    have ex : ∃ y, hit c y := ⟨x,lt,point⟩
    have chosen : hit c (pick c) := by
      unfold pick
      rw [dif_pos ex]
      exact Classical.choose_spec ex
    exact List.mem_map.mpr ⟨c,hc,one_mask valid chosen.1 lt chosen.2 point⟩
  simpa using size_le List.nodup_range all

/-- The old solver succeeds and its actual result must pay the
exponential lower bound, despite subsumption. -/
theorem previous (n : Nat) :
    ∃ cs, Symbolic.optimize (base n) = some cs ∧ 2^n ≤ cs.length := by
  have accepted : (Symbolic.optimize (base n)).isSome = true := by
    rw [Symbolic.optimize_eq,safe]
  obtain ⟨cs,ok⟩ := Option.isSome_iff_exists.mp accepted
  refine ⟨cs,ok,lower_bound (n := n) (fun g => ⟨(Symbolic.result ok).1 g,?_⟩)⟩
  intro hg
  obtain ⟨x,hx,rfl⟩ := (exact_masks n g).mp hg
  obtain ⟨a,ha,sub⟩ := Symbolic.covers_loops ok hg rfl
  obtain ⟨y,hy,rfl⟩ := (exact_masks n a).mp ((Symbolic.result ok).1 a ha)
  exact incomparable hy hx sub ▸ ha

#print axioms union
#print axioms exact_masks
#print axioms safe
#print axioms incomparable
#print axioms one_mask
#print axioms lower_bound
#print axioms previous

end Risp.HandlerGroup.SizeChange.Correlated
