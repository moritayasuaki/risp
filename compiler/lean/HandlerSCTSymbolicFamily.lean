import HandlerSCTSymbolic

/-!
A fixed source at slot 1 and n optional flags give 2^n distinct
incomparable change graphs. Each flag keeps its original value or
copies the source. All paths strictly decrease slot 0.
-/
namespace Risp.HandlerGroup.SizeChange.SymbolicFamily
open Symbolic

private def flag (mask i : Nat) : Arc :=
  some (if mask.testBit i then 1 else i+2, false)

def graph (n mask : Nat) : Graph :=
  ⟨"f","f",some (0,true) :: some (1,false) :: (List.range n).map (flag mask)⟩

def base (n : Nat) : List Graph :=
  graph n 0 :: (List.range n).map (fun i => graph n (2^i))

private def choices (i : Nat) : List Arc := [some (1,false), some (i+2,false)]

def cube (n : Nat) : Cube :=
  ⟨"f","f",[some (0,true)] :: [some (1,false)] :: (List.range n).map choices⟩

private theorem lookup (n x i : Nat) (hi : i < n) :
    (graph n x).arcs[i+2]? = some (flag x i) := by
  simp [graph, List.getElem?_eq_getElem (show i < (List.range n).length by simpa)]

theorem union (n a b : Nat) :
    compose (graph n a) (graph n b) = graph n (a ||| b) := by
  have same : ((List.range n).map (flag b)).map (follow (graph n a).arcs) =
      (List.range n).map (flag (a ||| b)) := by
    rw [List.map_map]
    apply List.map_inj_left.mpr
    intro i hi
    cases h : b.testBit i
    · simp [flag,h,follow,lookup n a i (List.mem_range.mp hi)]
    · simp [flag,h,follow,graph]
  simp only [compose, graph, List.map_cons] at same ⊢
  rw [same]
  rfl

private theorem represented (n x : Nat) : Holds (cube n) (graph n x) := by
  refine ⟨rfl,rfl, List.mem_cons_self, List.mem_cons_self, ?_⟩
  change Represents ((List.range n).map choices) ((List.range n).map (flag x))
  generalize List.range n = is
  induction is with
  | nil => trivial
  | cons i is ih =>
    refine ⟨?_,ih⟩
    cases h : x.testBit i <;> simp [flag,choices,h]

/-- Build the first k bits from generators, with a path witness. -/
private theorem build (n : Nat) (f : Nat → Bool) (k : Nat) (le : k ≤ n) :
    ∃ x, x < 2^k ∧ graph n x ∈ saturate (base n) ∧ ∀ i < k, x.testBit i = f i := by
  induction k with
  | zero => exact ⟨0,by decide,mem_saturate List.mem_cons_self,by simp⟩
  | succ k ih =>
    obtain ⟨x,hx,mem,bits⟩ := ih (by omega)
    let y := if f k then 2^k else 0
    have lt : 2^k < 2^(k+1) := Nat.pow_lt_pow_right (by decide) (by omega)
    refine ⟨x ||| y,Nat.or_lt_two_pow (Nat.lt_trans hx lt) ?_,?_,?_⟩
    · unfold y; split <;> omega
    · rw [← union]
      refine saturate_closed _ mem (mem_saturate ?_) rfl
      unfold y
      split
      · exact .tail _ (List.mem_map.mpr ⟨k,List.mem_range.mpr le,rfl⟩)
      · exact List.mem_cons_self
    · intro i hi
      by_cases eq : k = i
      · subst i
        cases h : f k <;> simp [y,h,Nat.testBit_lt_two_pow hx]
      · cases h : f k <;> simp [y,h,eq,bits i (by omega)]

/-- Recover a reachable mask from an arbitrary point of the product. -/
private theorem decode {n : Nat} {g : Graph} (h : Holds (cube n) g) :
    ∃ x, x < 2^n ∧ graph n x ∈ saturate (base n) ∧ g = graph n x := by
  obtain ⟨s,d,_|⟨a,_|⟨b,xs⟩⟩⟩ := g
  · exact False.elim h.2.2
  · exact False.elim h.2.2.2
  obtain ⟨rfl,rfl,ha,hb,h⟩ := h
  simp only [List.mem_singleton] at ha hb
  subst a b
  change Represents ((List.range n).map choices) xs at h
  let f := fun i : Nat => xs[i]? == some (some (1,false))
  obtain ⟨x,lt,mem,bits⟩ := build n f n (Nat.le_refl _)
  refine ⟨x,lt,mem,?_⟩
  have eq : xs = (List.range n).map (flag x) := by
    apply List.ext_getElem?
    intro i
    by_cases hi : i < n
    · have ok : i < (List.range n).length := by simpa
      obtain ⟨a,hit,ha⟩ := h.atSlot (i := i) (d := choices i)
        (by simp [List.getElem?_eq_getElem ok])
      simp [choices] at ha
      rcases ha with rfl | rfl <;>
        simp [List.getElem?_eq_getElem ok,flag,bits i hi,f,hit]
    · have no : (List.range n)[i]? = none := List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hi)
      rw [List.getElem?_map,no]
      cases hit : xs[i]? with
      | none => rfl
      | some a =>
        obtain ⟨_,atI,_⟩ := h.lookup hit
        simp [no] at atI
  rw [eq]
  rfl

theorem closed {n : Nat} {a b : Graph} (ha : Holds (cube n) a)
    (hb : Holds (cube n) b) : Holds (cube n) (compose a b) := by
  obtain ⟨x,_,_,rfl⟩ := decode ha
  obtain ⟨y,_,_,rfl⟩ := decode hb
  rw [union]
  exact represented n _

/-- The product denotes exactly the full nonempty composition closure. -/
theorem exact_cube (n : Nat) (g : Graph) :
    Holds (cube n) g ↔ g ∈ saturate (base n) := by
  constructor
  · intro h
    obtain ⟨_,_,mem,rfl⟩ := decode h
    exact mem
  · exact saturate_induction (base := base n) (P := Holds (cube n))
      (by
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · exact represented n _
        · obtain ⟨_,_,rfl⟩ := List.mem_map.mp tail
          exact represented n _)
      (fun _ _ ha hb _ => closed ha hb) g

theorem cube_safe (n : Nat) : safe (cube n).slots = true := by
  apply (safe_iff _).mpr
  intro xs h
  obtain ⟨x,_,_,same⟩ := decode (g := ⟨"f","f",xs⟩) (n := n) ⟨rfl,rfl,h⟩
  have eq := congrArg Graph.arcs same
  change xs = (graph n x).arcs at eq
  rw [eq]
  simp [graph,Frontier.fixed]

private theorem unique {n x y : Nat} (hx : x < 2^n) (hy : y < 2^n)
    (h : Sub (graph n x) (graph n y)) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · obtain ⟨_,hit,_⟩ := h.arc (k := if x.testBit i then 1 else i+2)
      (s := false) (lookup n x i hi)
    rw [lookup n y i hi] at hit
    cases p : x.testBit i <;> cases q : y.testBit i <;> simp [flag,p,q] at hit ⊢
  · have le := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy le)]

def masks (n : Nat) := (List.range (2^n)).map (graph n)

theorem masks_iff (n : Nat) (g : Graph) : g ∈ masks n ↔ Holds (cube n) g := by
  constructor
  · intro h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    exact represented n _
  · intro h
    obtain ⟨x,lt,_,rfl⟩ := decode h
    exact List.mem_map.mpr ⟨x,List.mem_range.mpr lt,rfl⟩

/-- Distinct masks point to different origins at some output slot,
so neither can be discarded by subsumption. -/
theorem incomparable (n : Nat) : Antichain (masks n) := by
  constructor
  · apply List.pairwise_map.mpr
    refine List.pairwise_lt_range.imp_of_mem ?_
    intro a b ha hb lt same
    apply Nat.ne_of_lt lt
    exact unique (List.mem_range.mp ha) (List.mem_range.mp hb) (same ▸ Sub.refl _)
  · intro a b ha hb le
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
    rw [unique (List.mem_range.mp hx) (List.mem_range.mp hy) le]

/-- The old antichain retains exactly 2^n graphs. A single product
represents the same set, with no additional combinations. -/
theorem previous (n : Nat) :
    ∃ out, Anti.optimize (base n) = some out ∧ out.length = 2^n ∧
      ∀ g, g ∈ out ↔ Holds (cube n) g := by
  have accepted : (Anti.optimize (base n)).isSome = true := by
    rw [Anti.optimize_eq,List.all_eq_true]
    intro g hg
    obtain ⟨_,_,_,rfl⟩ := decode ((exact_cube n g).mpr hg)
    simp [← Frontier.check_eq,Frontier.check,graph,Frontier.fixed]
  obtain ⟨out,ok⟩ := Option.isSome_iff_exists.mp accepted
  have sub : out ⊆ masks n :=
    fun g hg => (masks_iff n g).mpr ((exact_cube n g).mpr ((Anti.result ok).2.1 hg))
  have rev : masks n ⊆ out := by
    intro g hg
    have h := (masks_iff n g).mp hg
    have loop := h.1.symm.trans h.2.1
    obtain ⟨a,ha,le⟩ := Anti.covers_loops ok ((exact_cube n g).mp h) loop
    exact (incomparable n).eq (sub ha) hg le ▸ ha
  refine ⟨out,ok,?_,fun g => (Iff.intro (sub (a := g)) (rev (a := g))).trans (masks_iff n g)⟩
  have size := Nat.le_antisymm (size_le (Anti.result ok).1.nodup sub)
    (size_le (incomparable n).nodup rev)
  simpa [masks] using size

/-- For every n the executable symbolic solver accepts and represents
exactly the product. Incomparability upgrades its coverage guarantee to
membership in the returned collection itself. -/
theorem symbolic (n : Nat) :
    ∃ cs, Symbolic.optimize (base n) = some cs ∧ ∀ g, Member cs g ↔ Holds (cube n) g := by
  obtain ⟨gs,old,_,exactSet⟩ := previous n
  have accepted : (Symbolic.optimize (base n)).isSome = true := by
    rw [Symbolic.optimize_eq, ← Anti.optimize_eq, old]
    rfl
  obtain ⟨cs,ok⟩ := Option.isSome_iff_exists.mp accepted
  exact ⟨cs,ok,fun g => ⟨fun hg => (exact_cube n g).mpr ((Symbolic.result ok).1 g hg),
    fun hg => (preserves_minima ok old).1 g ((exactSet g).mpr hg)⟩⟩

/-- Kernel computation confirms the actual result packs 256 distinct
graphs into a single cube on the eight-flag instance. -/
theorem single_cube_eight : Symbolic.optimize (base 8) = some [cube 8] := by
  decide +kernel

theorem linear (n : Nat) :
    (base n).length = n+1 ∧ (cube n).slots.length = n+2 ∧
      (cube n).slots.flatten.length = 2*n+2 := by
  have twos : ((List.range n).map fun _ => 2).sum = n*2 := by
    change ((List.range n).map (Function.const Nat 2)).sum = _
    rw [List.map_const,List.sum_replicate_nat,List.length_range]
  simp [base,cube,List.length_flatten,List.map_map,Function.comp_def,choices,twos]
  omega

#print axioms exact_cube
#print axioms cube_safe
#print axioms closed
#print axioms incomparable
#print axioms previous
#print axioms symbolic
#print axioms single_cube_eight
#print axioms linear

end Risp.HandlerGroup.SizeChange.SymbolicFamily
