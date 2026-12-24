import HandlerSCTResidual

/-!
One restriction cannot grow a reduced decision DAG. Every surviving
decision is the image of an old decision under the same cofactor, even
when two branches collapse or share an entire subgraph.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Space

private theorem cofactor_image (v : Var) (b : Bool) {d : BDD} (hd : Reduced d) :
    (∀ u, After u d → After u (cofactor v b d)) ∧
    ∀ z, Reach (cofactor v b d) z → ∃ y, Reach d y ∧ cofactor v b y = z := by
  induction d with
  | leaf a =>
    have eq : cofactor v b (.leaf a) = .leaf a :=
      canonical (cofactor_reduced _ _ hd) hd (cofactor_eval v b hd)
    simp [eq,After,Reach]
  | node w l r stamp il ir =>
    have ⟨_,_,al,ar,rl,rr⟩ := hd
    obtain ⟨left,li⟩ := il rl
    obtain ⟨right,ri⟩ := ir rr
    let lo := cofactor v b l
    let hi := cofactor v b r
    have eq : cofactor v b (.node w l r stamp) =
        if v = w then (if b then hi else lo) else mk w lo hi := by
      apply canonical (cofactor_reduced _ _ hd)
      · split
        · split
          · exact cofactor_reduced _ _ rr
          · exact cofactor_reduced _ _ rl
        · exact mk_reduced (cofactor_reduced _ _ rl) (cofactor_reduced _ _ rr)
            (left _ al) (right _ ar)
      · intro f
        rw [cofactor_eval _ _ hd,eval]
        by_cases ne : v = w
        · subst v
          cases b <;> simp [lo,hi,cofactor_eval _ _ rl,cofactor_eval _ _ rr,assign]
        · rw [if_neg ne,eval_mk,cofactor_eval _ _ rl,cofactor_eval _ _ rr]
          simp [assign,Ne.symm ne]
    rw [eq]
    constructor
    · intro u h
      split
      · split
        · exact right u (by cases r <;> first | trivial | exact Before.trans h ar)
        · exact left u (by cases l <;> first | trivial | exact Before.trans h al)
      · exact after_mk h (left _ al) (right _ ar)
    · intro z hit
      have sub : z = cofactor v b (.node w l r stamp) ∨ Reach lo z ∨ Reach hi z := by
        rw [eq]
        by_cases same : v = w
        · rw [if_pos same] at hit
          split at hit
          · exact .inr (.inr hit)
          · exact .inr (.inl hit)
        · rw [if_neg same,mk] at hit ⊢
          by_cases identical : lo = hi
          · exact .inr (.inl (by rwa [if_pos identical] at hit))
          · rw [if_neg identical] at hit ⊢
            exact hit
      rcases sub with root | a | a
      · exact ⟨_,.inl rfl,root.symm⟩
      · obtain ⟨y,m,eqy⟩ := li z a
        exact ⟨y,.inr (.inl m),eqy⟩
      · obtain ⟨y,m,eqy⟩ := ri z a
        exact ⟨y,.inr (.inr m),eqy⟩

theorem cofactor_size (v : Var) (b : Bool) {d : BDD} (hd : Reduced d) :
    count [cofactor v b d] ≤ count [d] := by
  rw [← nodes_length,← nodes_length [d],← List.length_map (f := cofactor v b) (as := nodes [d])]
  apply size_le (nodes_nodup _)
  intro z mem
  obtain ⟨y,reach,eq⟩ := (cofactor_image v b hd).2 z (by simpa [mem_nodes] using mem)
  exact List.mem_map.mpr ⟨y,mem_nodes.mpr ⟨d,List.mem_singleton_self _,reach⟩,eq⟩

theorem size_mono {d : BDD} {ds : List BDD} (mem : d ∈ ds) : count [d] ≤ count ds := by
  rw [← nodes_length,← nodes_length ds]
  apply size_le (nodes_nodup _)
  intro z hit
  exact mem_nodes.mpr ⟨d,mem,by simpa [mem_nodes] using hit⟩

theorem step_size {ds : List BDD} {m : Nat} (red : ∀ d ∈ ds, Reduced d)
    (size : ∀ d ∈ ds, count [d] ≤ m) (v : Var) :
    ∀ e ∈ (problem.step ds v).2, count [e] ≤ m := by
  rw [problem_step]
  intro e he
  obtain ⟨d,mem,b,rfl⟩ := (mem_advance red).mp he
  exact Nat.le_trans (cofactor_size v b (red d mem)) (size d mem)

/-- Pessimistically charge each root for all of its own decisions,
allowing for a representation that never shares between roots. -/
theorem forest_size {ds : List BDD} {m : Nat} (size : ∀ d ∈ ds, count [d] ≤ m) :
    count ds ≤ ds.length * m := by
  induction ds with
  | nil => exact Nat.zero_le _
  | cons d ds ih =>
    have union : nodes (d :: ds) ⊆ nodes [d] ++ nodes ds := by
      intro z mem
      obtain ⟨x,hx,reach⟩ := mem_nodes.mp mem
      apply List.mem_append.mpr
      rcases List.mem_cons.mp hx with rfl | tail
      · exact .inl (mem_nodes.mpr ⟨x,List.mem_singleton_self _,reach⟩)
      · exact .inr (mem_nodes.mpr ⟨x,tail,reach⟩)
    have le := size_le (nodes_nodup _) union
    rw [nodes_length,List.length_append,nodes_length,nodes_length] at le
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.le_trans le (Nat.add_le_add (size d List.mem_cons_self)
      (ih (fun x h => size x (List.mem_cons_of_mem d h))))

/-- The local memo table grows monotonically and only keys visited
inside the original DAG can be added. -/
theorem split_keys (v : Var) (d : BDD) (cache : Pairs) :
    let out := (splitAt v d cache).2
    (∀ x ∈ cache, x ∈ out) ∧ (∀ x ∈ out, x ∈ cache ∨ Reach d x) := by
  induction d generalizing cache with
  | leaf => exact ⟨fun _ h => h,fun _ h => .inl h⟩
  | node w l r stamp il ir =>
    rw [splitAt]
    split
    · exact ⟨fun _ h => h,fun _ h => .inl h⟩
    split
    · exact ⟨fun _ h => h,fun _ h => .inl h⟩
    split
    · exact ⟨fun _ h => h,fun _ h => .inl h⟩
    · obtain ⟨keep,added⟩ := il cache
      obtain ⟨keep',added'⟩ := ir (splitAt v l cache).2
      refine ⟨fun x h => Std.HashMap.mem_insert.mpr (.inr (keep' x (keep x h))),?_⟩
      intro x mem
      rcases Std.HashMap.mem_insert.mp mem with eq | old
      · exact .inr (.inl (beq_iff_eq.mp eq).symm)
      rcases added' x old with left | right
      · exact (added x left).imp_right fun h => .inr (.inl h)
      · exact .inr (.inr (.inr right))

theorem cofactor_cache (v : Var) (d : BDD) : (splitAt v d ∅).2.size ≤ count [d] := by
  rw [← Std.HashMap.length_keys,← nodes_length]
  apply size_le Std.HashMap.nodup_keys
  intro x mem
  have hit := ((split_keys v d ∅).2 x (Std.HashMap.mem_keys.mp mem)).resolve_left (by simp)
  exact mem_nodes.mpr ⟨d,List.mem_singleton_self _,hit⟩

private theorem join {w : Var} {x y z : BDD} (hit : Reach x z ∨ Reach y z) :
    Reach (mk w x y) z := by
  unfold mk
  split
  · rename_i eq
    exact hit.elim id (fun h => eq.symm ▸ h)
  · exact .inr hit

private def InPair (p : BDD × BDD) (z : BDD) := Reach p.1 z ∨ Reach p.2 z

/-- Each new memoized value lies inside the two returned DAGs. Reduction
at a parent can merge both children but cannot lose either child's nodes. -/
private theorem split_values (v : Var) (d : BDD) (cache : Pairs) :
    let out := splitAt v d cache
    ∀ (k : BDD) p, out.2[k]? = some p →
      cache[k]? = some p ∨ ∀ z, InPair p z → InPair out.1 z := by
  induction d generalizing cache with
  | leaf => exact fun _ _ h => .inl h
  | node w l r stamp il ir =>
    rw [splitAt]
    split
    · exact fun _ _ h => .inl h
    split
    · exact fun _ _ h => .inl h
    split
    · exact fun _ _ h => .inl h
    · dsimp only
      intro k p found
      simp only [Std.HashMap.getElem?_insert] at found
      split at found
      · cases found
        exact .inr fun _ h => h
      rcases ir (splitAt v l cache).2 k p found with mid | right
      · rcases il cache k p mid with old | left
        · exact .inl old
        · right
          intro z hit
          rcases left z hit with lo | hi
          · exact .inl (join (.inl lo))
          · exact .inr (join (.inl hi))
      · right
        intro z hit
        rcases right z hit with lo | hi
        · exact .inl (join (.inr lo))
        · exact .inr (join (.inr hi))

def cachedRoots (cache : Pairs) := cache.toList.flatMap fun (_,p) => [p.1,p.2]

theorem cofactor_cache_nodes (v : Var) {d : BDD} (hd : Reduced d) :
    count (cachedRoots (splitAt v d ∅).2) ≤ 2 * count [d] := by
  have sub : nodes (cachedRoots (splitAt v d ∅).2) ⊆
      nodes [cofactor v false d] ++ nodes [cofactor v true d] := by
    intro z mem
    obtain ⟨e,he,reach⟩ := mem_nodes.mp mem
    obtain ⟨⟨k,p⟩,cached,eq⟩ := List.mem_flatMap.mp he
    have part : InPair p z := by
      simp at eq
      rcases eq with rfl | rfl
      · exact .inl reach
      · exact .inr reach
    have hit := Std.HashMap.mem_toList_iff_getElem?_eq_some.mp cached
    have inside := ((split_values v d ∅ k p hit).resolve_left (by simp)) z part
    apply List.mem_append.mpr
    simpa [mem_nodes] using
      (show Reach (cofactor v false d) z ∨ Reach (cofactor v true d) z from inside)
  have le := size_le (nodes_nodup _) sub
  rw [nodes_length,List.length_append,nodes_length,nodes_length] at le
  rw [Nat.two_mul]
  exact Nat.le_trans le (Nat.add_le_add (cofactor_size _ _ hd) (cofactor_size _ _ hd))

/-- Count exactly the productive cache misses. Each such call invokes
`mk` twice. The right subtree starts with the actual left cache. -/
def splitMisses (v : Var) (d : BDD) (cache : Pairs) : Nat :=
  match d with
  | .leaf _ => 0
  | .node w l r _ =>
    if v = w then 0
    else if Before v w then 0
    else match cache[d]? with
      | some _ => 0
      | none => splitMisses v l cache + splitMisses v r (splitAt v l cache).2 + 1

private theorem within {d z : BDD} (reach : Reach d z) : sizeOf z ≤ sizeOf d := by
  induction d with
  | leaf => contradiction
  | node w l r stamp il ir =>
    rcases reach with rfl | left | right
    · exact Nat.le_refl _
    · have := il left
      simp only [BDD.node.sizeOf_spec]
      omega
    · have := ir right
      simp only [BDD.node.sizeOf_spec]
      omega

/-- All misses add fresh keys. A descendant can never have added its
ancestor in the time between the failed lookup and insertion. -/
theorem split_growth (v : Var) (d : BDD) (cache : Pairs) :
    (splitAt v d cache).2.size = cache.size + splitMisses v d cache := by
  induction d generalizing cache with
  | leaf => rfl
  | node w l r stamp il ir =>
    let d := BDD.node w l r stamp
    let mid := (splitAt v l cache).2
    rw [splitAt,splitMisses]
    by_cases eq : v = w
    · simp [eq]
    by_cases earlier : Before v w
    · simp [eq,earlier]
    simp only [if_neg eq,if_neg earlier]
    cases hit : cache[d]? with
    | some p => rfl
    | none =>
      have fresh : d ∉ (splitAt v r mid).2 := by
        intro mem
        rcases (split_keys v r mid).2 d mem with left | right
        · rcases (split_keys v l cache).2 d left with old | sub
          · simp [Std.HashMap.mem_iff_isSome_getElem?,hit] at old
          · have bad := within sub
            simp [d] at bad
            omega
        · have bad := within right
          simp [d] at bad
          omega
      rw [Std.HashMap.size_insert,if_neg fresh,ir,il]
      simp only [Nat.add_assoc]

theorem cofactor_misses (v : Var) (d : BDD) : splitMisses v d ∅ ≤ count [d] := by
  simpa [split_growth] using cofactor_cache v d

#print axioms cofactor_misses
#print axioms cofactor_cache_nodes
#print axioms split_keys
#print axioms cofactor_cache
#print axioms forest_size
#print axioms cofactor_size
#print axioms size_mono
#print axioms step_size
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Space
