import HandlerSCTProbeForest

/-!
Exact input size for the root-probe family. The fixed roots contribute
six nodes. Each guard adds one node and shares its complete chain
with the pool. The shared tails in the pool are counted level by level.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Probe

private theorem count_eq {ds xs : List BDD} (nd : xs.Nodup)
    (eq : ∀ d, d ∈ nodes ds ↔ d ∈ xs) : count ds = xs.length := by
  rw [← nodes_length]
  exact Nat.le_antisymm (size_le (nodes_nodup _) (fun d => (eq d).mp))
    (size_le nd (fun d => (eq d).mpr))

private theorem fixed_size : count fixed = 6 := by
  have nd : (fixed ++ [bit false,bit true]).Nodup := by
    have neq : bit false ≠ bit true := by
      simp [bit,Barrier.atom,Barrier.chain_true,Barrier.chain.eq_1]
      decide
    refine List.nodup_append.mpr ⟨fixed_live.nd,by simp [neq],?_⟩
    intro a ha b hb
    rcases List.mem_cons.mp hb with rfl|mem
    · exact (List.nodup_append.mp (gate_live false).nd).2.2 _ ha _ List.mem_cons_self
    · obtain rfl := List.mem_singleton.mp mem
      exact (List.nodup_append.mp (gate_live true).nd).2.2 _ ha _ List.mem_cons_self
  have eq (d : BDD) : d ∈ nodes fixed ↔ d ∈ fixed ++ [bit false,bit true] := by
    simp [mem_nodes,fixed,bit,Barrier.atom,Barrier.chain_true,Barrier.chain.eq_1,Reach]
    grind
  exact count_eq nd eq

private theorem root_dep {d : BDD} {v l r h} (rd : Reduced d)
    (path : Reach d (.node v l r h)) : Depends d v := by
  induction d with
  | leaf => contradiction
  | node w a b s ia ib =>
    rw [depends_node rd]
    rcases path with same|left|right
    · exact .inl (BDD.node.inj same).1
    · exact .inr (.inl (ia rd.2.2.2.2.1 left))
    · exact .inr (.inr (ib rd.2.2.2.2.2 right))

private theorem labels {k : Nat} {v l r h} :
    (.node v l r h ∈ nodes fixed → v.1 < 3) ∧
    (.node v l r h ∈ guards k → v.1 = 3) ∧
    (.node v l r h ∈ nodes (pool k) → 4 ≤ v.1) := by
  refine ⟨fun m => ?_,fun m => ?_,fun m => ?_⟩
  · obtain ⟨d,hd,path⟩ := mem_nodes.mp m
    exact below v ((fixed_live.support v).mpr ⟨d,hd,root_dep (fixed_live.red d hd) path⟩)
  · obtain ⟨d,_,eq⟩ := List.mem_map.mp m
    exact congrArg Prod.fst (BDD.node.inj eq).1.symm
  · obtain ⟨d,hd,path⟩ := mem_nodes.mp m
    exact above k v ((pool_dep hd v).mp (root_dep (pool_red hd) path))

private theorem decision {ds : List BDD} {d : BDD} (m : d ∈ nodes ds) :
    ∃ v l r h, d = .node v l r h := by
  obtain ⟨a,ha,hit⟩ := mem_nodes.mp m
  clear ha
  induction a with
  | leaf => contradiction
  | node w l r h il ir =>
    rcases hit with rfl|left|right
    · exact ⟨_,_,_,_,rfl⟩
    · exact il left
    · exact ir right

private theorem disjoint (k : Nat) :
    (nodes fixed ++ (guards k ++ nodes (pool k))).Nodup := by
  have nd := (List.nodup_append.mp (List.nodup_append.mp (base_live k).nd).2.1).2.1
  refine List.nodup_append.mpr ⟨nodes_nodup _,List.nodup_append.mpr ⟨nd,nodes_nodup _,?_⟩,?_⟩
  · rintro a ha b hb rfl
    obtain ⟨v,l,r,h,rfl⟩ := decision hb
    exact Nat.not_le_of_gt (by rw [(labels.2.1 ha)]; decide) (labels.2.2 hb)
  · rintro a ha b hb rfl
    obtain ⟨v,l,r,h,rfl⟩ := decision ha
    have lt := (labels (k := k)).1 ha
    rcases List.mem_append.mp hb with m|m
    · exact Nat.ne_of_lt lt (labels.2.1 m)
    · exact Nat.not_le_of_gt (Nat.lt_succ_of_lt lt) (labels.2.2 m)

private theorem parts (k : Nat) (d : BDD) :
    d ∈ nodes (base k) ↔ d ∈ nodes fixed ++ (guards k ++ nodes (pool k)) := by
  simp only [base,mem_nodes,List.mem_append,guards,List.mem_map,or_and_right,exists_or]
  constructor
  · rintro (hit|hit|⟨a,⟨b,hb,rfl⟩,path⟩)
    · exact .inr (.inr hit)
    · exact .inl hit
    · rcases path with rfl|empty|hit
      · exact .inr (.inl ⟨_,hb,rfl⟩)
      · contradiction
      · exact .inr (.inr ⟨_,hb,hit⟩)
  · rintro (hit|⟨b,hb,rfl⟩|hit)
    · exact .inr (.inl hit)
    · exact .inr (.inr ⟨_,⟨_,hb,rfl⟩,.inl rfl⟩)
    · exact .inl hit

theorem base_size (k : Nat) : 3 * count (base k) + 1 = 4^(k+1) + 3 * (4^k + 6) := by
  rw [count_eq (disjoint k) (parts k),List.length_append,List.length_append,nodes_length,
    fixed_size,guards,List.length_map,pool_length,nodes_length]
  have levels := pool_count k
  omega

#print axioms base_size
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Probe
