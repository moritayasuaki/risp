import HandlerSCTBarrierChain

/-! A supply of distinct reduced roots sharing the same support.
A literal at the first test is conjoined or disjoined with a smaller
chain. Its sign and connective give four independent choices. -/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Probe

private def test (i : Nat) : Var := (i,none)

private def vars (i : Nat) : Nat → List Var
  | 0 => [test i]
  | k+1 => test i :: vars (i+1) k

def tests (k : Nat) := vars 4 k

private def node (v : Var) (l r : BDD) := BDD.node v l r (nodeHash v l r)

private def extend (v : Var) (d : BDD) :=
  [node v (.leaf false) d, node v d (.leaf false),
   node v (.leaf true) d, node v d (.leaf true)]

private def chains (i : Nat) : Nat → List BDD
  | 0 => [node (test i) (.leaf false) (.leaf true)]
  | k+1 => (chains (i+1) k).flatMap (extend (test i))

def pool (k : Nat) := chains 4 k

variable {i k : Nat} {d e : BDD}

private theorem vars_above {v : Var} (mem : v ∈ vars i k) : i ≤ v.1 := by
  induction k generalizing i with
  | zero =>
    obtain rfl := List.mem_singleton.mp mem
    exact Nat.le_refl _
  | succ k ih =>
    rcases List.mem_cons.mp mem with rfl|tail
    · exact Nat.le_refl _
    · exact Nat.le_trans (Nat.le_succ _) (ih tail)

theorem tests_length (k : Nat) : (tests k).length = k+1 := by
  suffices ∀ i, (vars i k).length = k+1 from this 4
  induction k with
  | zero => intro; rfl
  | succ k ih => simp [vars,ih]

theorem tests_sorted (k : Nat) : (tests k).Pairwise Before := by
  suffices ∀ i, (vars i k).Pairwise Before from this 4
  induction k with
  | zero => simp [vars]
  | succ k ih =>
    intro i
    exact List.pairwise_cons.mpr ⟨fun v mem => Or.inl (vars_above mem), ih (i+1)⟩

theorem above (k : Nat) (v : Var) (mem : v ∈ tests k) : 4 ≤ v.1 :=
  vars_above mem

private theorem head_of (mem : d ∈ chains i k) :
    ∃ l r, d = node (test i) l r := by
  cases k with
  | zero => exact ⟨_,_,List.mem_singleton.mp mem⟩
  | succ k =>
    obtain ⟨e,_,he⟩ := List.mem_flatMap.mp mem
    simp only [extend,List.mem_cons,List.not_mem_nil,or_false] at he
    rcases he with rfl|rfl|rfl|rfl <;> exact ⟨_,_,rfl⟩

theorem pool_after {k d} (mem : d ∈ pool k) : After (3,none) d := by
  obtain ⟨l,r,rfl⟩ := head_of mem
  exact .inl (by decide : 3 < 4)

private theorem red (mem : d ∈ chains i k) : Reduced d := by
  induction k generalizing i d with
  | zero =>
    obtain rfl := List.mem_singleton.mp mem
    exact ⟨rfl,by simp,trivial,trivial,trivial,trivial⟩
  | succ k ih =>
    obtain ⟨e,he,hd⟩ := List.mem_flatMap.mp mem
    have prev := ih he
    obtain ⟨l,r,rfl⟩ := head_of he
    have after : After (test i) (node (test (i+1)) l r) := .inl (Nat.lt_succ_self _)
    simp only [extend,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl
    · exact ⟨rfl,by simp [node],trivial,after,trivial,prev⟩
    · exact ⟨rfl,by simp [node],after,trivial,prev,trivial⟩
    · exact ⟨rfl,by simp [node],trivial,after,trivial,prev⟩
    · exact ⟨rfl,by simp [node],after,trivial,prev,trivial⟩

theorem pool_red {k d} (mem : d ∈ pool k) : Reduced d := red mem

private theorem dep (mem : d ∈ chains i k) (v : Var) :
    Depends d v ↔ v ∈ vars i k := by
  have off (b : Bool) : ¬ Depends (.leaf b) v := by simp [Depends,eval]
  induction k generalizing i d with
  | zero =>
    have ok := red mem
    obtain rfl := List.mem_singleton.mp mem
    rw [node,depends_node ok]
    simp [vars,off]
  | succ k ih =>
    have ok := red mem
    obtain ⟨e,he,hd⟩ := List.mem_flatMap.mp mem
    have tail := ih he
    simp only [extend,List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl|rfl|rfl <;> rw [node,depends_node ok] <;> simp [off,vars,tail]

theorem pool_dep {k d} (mem : d ∈ pool k) (v : Var) :
    Depends d v ↔ v ∈ tests k := dep mem v

private theorem length_extend (v : Var) (ds : List BDD) :
    (ds.flatMap (extend v)).length = ds.length * 4 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
    rfl

private theorem chains_length (i k : Nat) : (chains i k).length = 4^k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => rw [chains,length_extend,ih,Nat.pow_succ]

theorem pool_length (k : Nat) : (pool k).length = 4^k := chains_length 4 k

private def tailOf : BDD → BDD
  | .node _ (.leaf _) r _ => r
  | .node _ l _ _ => l
  | .leaf b => .leaf b

private theorem recover (v : Var) (he : e ∈ chains i k) (mem : d ∈ extend v e) :
    tailOf d = e := by
  obtain ⟨l,r,rfl⟩ := head_of he
  simp only [extend,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl|rfl|rfl|rfl <;> rfl

private theorem nodup_extend (v : Var) {ds : List BDD} (nd : ds.Nodup)
    (sub : ds ⊆ chains i k) : (ds.flatMap (extend v)).Nodup := by
  induction ds with
  | nil => simp
  | cons e es ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp nd
    obtain ⟨he,hs⟩ := List.cons_subset.mp sub
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨?_,ih rest hs,?_⟩
    · obtain ⟨l,r,rfl⟩ := head_of he
      simp [extend,node]
    · intro a ha b hb eq
      subst b
      obtain ⟨d,hd,mem⟩ := List.mem_flatMap.mp hb
      have same := (recover v he ha).symm.trans (recover v (hs hd) mem)
      exact absent (same.symm ▸ hd)

private theorem chains_nodup (i k : Nat) : (chains i k).Nodup := by
  induction k generalizing i with
  | zero => simp [chains]
  | succ k ih => exact nodup_extend (test i) (ih (i+1)) (fun _ mem => mem)

theorem pool_nodup (k : Nat) : (pool k).Nodup := chains_nodup 4 k

private theorem tails_count (i k : Nat) :
    count ((chains i (k+1)).flatMap (children (test i))) = count (chains (i+1) k) := by
  rw [← nodes_length,← nodes_length (chains (i+1) k)]
  apply Nat.le_antisymm <;> apply size_le (nodes_nodup _) <;> intro b hb <;>
    obtain ⟨d,hd,p⟩ := mem_nodes.mp hb
  · obtain ⟨e,he,h⟩ := List.mem_flatMap.mp hd
    obtain ⟨f,hf,c⟩ := List.mem_flatMap.mp he
    simp only [extend,List.mem_cons,List.not_mem_nil,or_false] at c
    rcases c with rfl|rfl|rfl|rfl <;> simp [children,node] at h <;>
      rcases h with rfl|rfl <;> first | contradiction | exact mem_nodes.mpr ⟨_,hf,p⟩
  · refine mem_nodes.mpr ⟨d,List.mem_flatMap.mpr ⟨node (test i) (.leaf false) d,?_,?_⟩,p⟩
    · exact List.mem_flatMap.mpr ⟨d,hd,List.mem_cons_self⟩
    · simp [children,node]

/-- The four choices over each tail share all their descendants.
The underlying DAG therefore has one level of each size 1, 4, …, 4^k. -/
theorem pool_count (k : Nat) : 3 * count (pool k) + 1 = 4^(k+1) := by
  suffices ∀ i, 3 * count (chains i k) + 1 = 4^(k+1) from this 4
  induction k with
  | zero =>
    intro i
    rw [count_step (test i) _ (chains_nodup i 0) (by
      intro d mem
      obtain ⟨l,r,rfl⟩ := head_of mem
      exact ⟨red mem,.inr (by simp [node,hasRoot])⟩)]
    simp only [chains,node,hasRoot,children,List.filter_cons,decide_true,if_true,
      List.flatMap_cons,List.flatMap_nil,List.append_nil,List.filter_nil]
    rfl
  | succ k ih =>
    intro i
    have root (d) (mem : d ∈ chains i (k+1)) : hasRoot (test i) d = true := by
      obtain ⟨l,r,rfl⟩ := head_of mem
      simp [node,hasRoot]
    rw [count_step (test i) _ (chains_nodup i (k+1)) (fun d m => ⟨red m,.inr (root d m)⟩),
      List.filter_eq_self.mpr root,chains_length,tails_count,Nat.pow_succ 4 (k+1)]
    have prev := ih (i+1)
    omega

#print axioms pool_count

#print axioms pool_length
#print axioms pool_nodup
#print axioms tests_length
#print axioms tests_sorted
#print axioms above
#print axioms pool_red
#print axioms pool_dep
#print axioms pool_after
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Probe
