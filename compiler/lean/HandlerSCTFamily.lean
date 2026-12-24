import HandlerSCTAntichain

/-!
An exponential gap on diagonal size-change graphs. Every graph strictly
decreases slot zero. The bits of a mask record which additional slots
decrease strictly. Composition takes the union of the chosen slots.
-/
namespace Risp.HandlerGroup.SizeChange.Family

private def slot (mask i : Nat) : Arc := some (i+1,mask.testBit i)

def graph (n mask : Nat) : Graph :=
  ⟨"f","f", some (0,true) :: (List.range n).map (slot mask)⟩

def base (n : Nat) : List Graph :=
  graph n 0 :: (List.range n).map (fun i => graph n (2^i))

theorem base_length (n : Nat) : (base n).length = n+1 := by simp [base]

private theorem lookup (n mask i : Nat) (hi : i < n) :
    (graph n mask).arcs[i+1]? = some (slot mask i) := by
  simp [graph, List.getElem?_eq_getElem (show i < (List.range n).length by simpa)]

private theorem union (n a b : Nat) :
    compose (graph n a) (graph n b) = graph n (a ||| b) := by
  have same : ((List.range n).map (slot b)).map (follow (graph n a).arcs) =
      (List.range n).map (slot (a ||| b)) := by
    rw [List.map_map]
    apply List.map_inj_left.mpr
    intro i hi
    simp [slot,follow,lookup n a i (List.mem_range.mp hi)]
  simp only [compose, graph, List.map_cons] at same ⊢
  rw [same]
  rfl

private theorem next_bit (x k : Nat) :
    x % 2^(k+1) = (x % 2^k) ||| (if x.testBit k then 2^k else 0) := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases eq : k = i
  · subst i
    cases h : x.testBit k <;> simp [h]
  · have same : i < k+1 ↔ i < k := by omega
    cases h : x.testBit k <;> simp [same,eq]

private theorem prefix_mem (n x k : Nat) (le : k ≤ n) :
    graph n (x % 2^k) ∈ saturate (base n) := by
  induction k with
  | zero =>
    simp only [Nat.pow_zero, Nat.mod_one]
    exact mem_saturate List.mem_cons_self
  | succ k ih =>
    rw [next_bit, ← union]
    refine saturate_closed _ (ih (by omega)) (mem_saturate ?_) rfl
    split
    · exact .tail _ (List.mem_map.mpr ⟨k,List.mem_range.mpr le,rfl⟩)
    · exact List.mem_cons_self

private theorem injective (n a b : Nat) (ha : a < 2^n) (hb : b < 2^n)
    (same : graph n a = graph n b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have eq := lookup n a i hi
    rw [same,lookup n b i hi] at eq
    exact (by simpa [slot] using eq.symm)
  · have le := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le ha le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hb le)]

def masks (n : Nat) := (List.range (2^n)).map (graph n)

/-- The full closure contains a distinct graph for each n-bit mask. -/
theorem exponential (n : Nat) :
    (masks n).Nodup ∧ (masks n).length = 2^n ∧ masks n ⊆ saturate (base n) := by
  unfold masks
  refine ⟨?_, by simp, ?_⟩
  · apply List.pairwise_map.mpr
    refine List.pairwise_lt_range.imp_of_mem ?_
    intro a b ha hb lt same
    exact (Nat.ne_of_lt lt) (injective n a b (List.mem_range.mp ha) (List.mem_range.mp hb) same)
  · intro g hg
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
    simpa [Nat.mod_eq_of_lt (List.mem_range.mp ha)] using prefix_mem n a n (Nat.le_refl _)

private theorem least (n x : Nat) : Sub (graph n 0) (graph n x) := by
  refine ⟨rfl,rfl,?_⟩
  simp only [graph,List.isEqv]
  rw [Bool.and_eq_true]
  refine ⟨rfl,?_⟩
  generalize List.range n = xs
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    simp only [List.map_cons,List.isEqv,ih,Bool.and_true]
    simp only [slot,Nat.zero_testBit]
    change ((i+1 == i+1) && (!false || x.testBit i)) = true
    simp

private theorem seed (n : Nat) :
    reduce [] (cyclic (base n)) = [graph n 0] := by
  let xs := reduce [] (cyclic (base n))
  have minimal := reduce_antichain empty_antichain (cyclic (base n))
  have lower : ∀ g ∈ xs, Sub (graph n 0) g := by
    intro g hg
    have mem := reduce_subset [] (cyclic (base n)) hg
    rw [List.nil_append] at mem
    rcases List.mem_cons.mp (cyclic_subset (base n) mem) with rfl | rest
    · exact Sub.refl _
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp rest
      exact least n _
  have here : graph n 0 ∈ cyclic (base n) := mem_cyclic.mpr ⟨List.mem_cons_self,.refl⟩
  obtain ⟨a,ha,ab⟩ := reduce_covers [] _ _ (List.mem_append_right _ here)
  have member : graph n 0 ∈ xs := ab.antisymm (lower a ha) ▸ ha
  have unique : ∀ g ∈ xs, g = graph n 0 :=
    fun g hg => (minimal.eq member hg (lower g hg)).symm
  have nd : xs.Nodup := minimal.nodup
  change xs = _
  clear_value xs
  cases xs with
  | nil => contradiction
  | cons x t =>
    have eq := unique x List.mem_cons_self
    subst x
    cases t with
    | nil => rfl
    | cons y ys =>
      have next := unique y (.tail _ List.mem_cons_self)
      subst y
      exact False.elim ((List.nodup_cons.mp nd).1 List.mem_cons_self)

/-- Only the all-weak optional mask is retained. The one extension
the algorithm computes is its idempotent square. -/
theorem singleton (n : Nat) : Anti.run (base n) = ⟨some [graph n 0],1⟩ := by
  apply Anti.run_singleton _ _ (seed n) rfl
  · exact union n 0 0
  · simp [Frontier.check,graph,Frontier.fixed]

/-- Every mask is a self-graph, so cycle pruning alone retains all
the distinct graphs witnessed by `exponential`. -/
theorem previous (n : Nat) :
    ∃ out, optimize (base n) = some out ∧ masks n ⊆ out := by
  have accepted : (optimize (base n)).isSome = true := by
    rw [optimize_eq, ← Anti.optimize_eq, Anti.optimize, singleton]
    rfl
  obtain ⟨out,ok⟩ := Option.isSome_iff_exists.mp accepted
  refine ⟨out,ok,?_⟩
  intro g hg
  have full := (exponential n).2.2 hg
  obtain ⟨x,_,rfl⟩ := List.mem_map.mp hg
  exact (self_graphs ok _ rfl).mpr full

#print axioms exponential
#print axioms previous
#print axioms singleton
end Risp.HandlerGroup.SizeChange.Family
