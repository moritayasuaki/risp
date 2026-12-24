import HandlerSCTROBDD

/-!
Count distinct decision nodes over a whole forest. At one level, count
each root that tests the current variable once. Both of its children
join the next frontier. All other roots pass through unchanged.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact

def count (ds : List BDD) := (ds.foldl collect (∅ : Std.HashSet BDD)).size

def hasRoot (v : Var) : BDD → Bool
  | .leaf _ => false
  | .node w .. => decide (v = w)

def children (v : Var) : BDD → List BDD
  | .leaf b => [.leaf b]
  | d@(.node w l r _) => if v = w then [l,r] else [d]

/-- Terminals contribute no decision nodes. -/
def Reach : BDD → BDD → Prop
  | .leaf _, _ => False
  | d@(.node _ l r _), z => z = d ∨ Reach l z ∨ Reach r z

variable {d x z : BDD}

theorem Reach.trans (h : Reach d x) (k : Reach x z) : Reach d z := by
  induction d with
  | leaf => contradiction
  | node v l r s il ir =>
    rcases h with rfl | a | b
    · exact k
    · exact .inr (.inl (il a))
    · exact .inr (.inr (ir b))

/-- A recursive visit may already have marked an ancestor while its
children are still pending. Such a larger node cannot be visited again
inside this call. -/
private theorem collect_iff (d : BDD) (seen : Std.HashSet BDD)
    (prior : ∀ x ∈ seen, sizeOf x ≤ sizeOf d → ∀ z, Reach x z → z ∈ seen) (z : BDD) :
    z ∈ collect seen d ↔ z ∈ seen ∨ Reach d z := by
  induction d generalizing seen z with
  | leaf => simp [collect,Reach]
  | node v l r s il ir =>
    let d := BDD.node v l r s
    rw [collect]
    split
    · rename_i hit
      exact ⟨Or.inl,fun h => h.elim id (prior d hit (Nat.le_refl _) z)⟩
    have left := il (seen.insert d) (by
      intro x hx small y sub
      obtain eq | old := Std.HashSet.mem_insert.mp hx
      · have size := congrArg sizeOf (beq_iff_eq.mp eq)
        simp [d] at size
        omega
      · exact Std.HashSet.mem_insert.mpr (.inr (prior x old (by simp; omega) y sub)))
    have right := ir (collect (seen.insert d) l) (by
      intro x hx small y sub
      rw [left] at hx ⊢
      rcases hx with inserted | child
      · obtain eq | old := Std.HashSet.mem_insert.mp inserted
        · have size := congrArg sizeOf (beq_iff_eq.mp eq)
          simp [d] at size
          omega
        · exact .inl (Std.HashSet.mem_insert.mpr (.inr (prior x old (by simp; omega) y sub)))
      · exact .inr (child.trans sub))
    rw [right,left,Std.HashSet.mem_insert,beq_iff_eq]
    rw [Reach]
    simp only [or_assoc,eq_comm (a := d),or_left_comm (a := z = d) (b := z ∈ seen)]
    rfl

private theorem walk (ds : List BDD) (seen : Std.HashSet BDD)
    (prior : ∀ x ∈ seen, ∀ z, Reach x z → z ∈ seen) (z : BDD) :
    z ∈ ds.foldl collect seen ↔ z ∈ seen ∨ ∃ d ∈ ds, Reach d z := by
  induction ds generalizing seen with
  | nil => simp
  | cons d ds ih =>
    have hit := collect_iff d seen (fun x hx _ => prior x hx)
    have step := ih (collect seen d) (by
      intro x hx y sub
      rw [hit] at hx ⊢
      exact hx.imp (fun old => prior x old _ sub) (fun h => h.trans sub))
    rw [List.foldl_cons,step,hit]
    simp [or_assoc]

def nodes (ds : List BDD) := (ds.foldl collect (∅ : Std.HashSet BDD)).toList

theorem mem_nodes {ds : List BDD} : z ∈ nodes ds ↔ ∃ d ∈ ds, Reach d z := by
  rw [nodes,Std.HashSet.mem_toList,walk _ _ (by simp)]
  simp

theorem nodes_nodup (ds : List BDD) : (nodes ds).Nodup :=
  Std.HashSet.distinct_toList.imp fun h eq => Bool.eq_false_iff.mp h (beq_iff_eq.mpr eq)

theorem nodes_length (ds : List BDD) : (nodes ds).length = count ds :=
  Std.HashSet.length_toList

private theorem same_length {as bs : List BDD} (na : as.Nodup) (nb : bs.Nodup)
    (h : ∀ d, d ∈ as ↔ d ∈ bs) : as.length = bs.length :=
  Nat.le_antisymm (size_le na (fun d => (h d).mp)) (size_le nb (fun d => (h d).mpr))

theorem count_congr {as bs : List BDD} (h : ∀ d, d ∈ as ↔ d ∈ bs) : count as = count bs := by
  rw [← nodes_length,← nodes_length bs]
  exact same_length (nodes_nodup _) (nodes_nodup _) (by simp only [mem_nodes,h,implies_true])

theorem count_leaves (ds : List BDD) (h : ∀ d ∈ ds, ∃ b, d = .leaf b) : count ds = 0 := by
  rw [← nodes_length,List.length_eq_zero_iff]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro z hit
  obtain ⟨d,hd,r⟩ := mem_nodes.mp hit
  obtain ⟨b,rfl⟩ := h d hd
  contradiction

theorem count_table (t : Table) : t.nodeCount = count (t.data.toList.map Prod.snd) := by
  rw [Table.nodeCount,Std.HashMap.fold_eq_foldl_toList,count,List.foldl_map]

theorem count_nil : count [] = 0 := rfl

theorem count_add_false (ds : List BDD) : count (.leaf false :: ds) = count ds := rfl

private theorem split_reach (v : Var) (d z : BDD) :
    Reach d z ↔ (z = d ∧ hasRoot v d = true) ∨ ∃ y ∈ children v d, Reach y z := by
  cases d with
  | leaf => simp [Reach,hasRoot,children]
  | node w l r s =>
    by_cases eq : v = w
    · simp [eq,Reach,hasRoot,children]
    · simp [eq,hasRoot,children]

private theorem split_nodes (v : Var) (ds : List BDD) (z : BDD) :
    z ∈ nodes ds ↔ z ∈ ds.filter (hasRoot v) ++ nodes (ds.flatMap (children v)) := by
  simp only [List.mem_append,List.mem_filter,mem_nodes,List.mem_flatMap]
  constructor
  · rintro ⟨d,hd,hit⟩
    rcases (split_reach v d z).mp hit with ⟨rfl,eq⟩ | ⟨y,hy,rest⟩
    · exact .inl ⟨hd,eq⟩
    · exact .inr ⟨y,⟨d,hd,hy⟩,rest⟩
  · rintro (⟨hd,eq⟩ | ⟨y,⟨d,hd,hy⟩,rest⟩)
    · exact ⟨z,hd,(split_reach v z z).mpr (.inl ⟨rfl,eq⟩)⟩
    · exact ⟨d,hd,(split_reach v d z).mpr (.inr ⟨y,hy,rest⟩)⟩

variable {v : Var}

private theorem child_later (rd : Reduced d) (h : After v d ∨ hasRoot v d = true)
    (hx : x ∈ children v d) : Reduced x ∧ After v x := by
  cases d with
  | leaf =>
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨rd,trivial⟩
  | node w l r s =>
    by_cases eq : v = w
    · subst w
      simp [children] at hx
      rcases hx with rfl | rfl
      · exact ⟨rd.2.2.2.2.1,rd.2.2.1⟩
      · exact ⟨rd.2.2.2.2.2,rd.2.2.2.1⟩
    · simp [children,eq] at hx
      subst x
      exact ⟨rd,h.resolve_right (by simp [hasRoot,eq])⟩

private theorem strictly_later (rd : Reduced d) (h : After v d) (hit : Reach d z) :
    hasRoot v z ≠ true := by
  induction d with
  | leaf => contradiction
  | node w l r s il ir =>
    have vw : Before v w := h
    rcases hit with rfl | left | right
    · intro eq
      have same : v = w := of_decide_eq_true eq
      subst w
      exact vw.asymm vw
    · apply il rd.2.2.2.2.1 _ left
      cases l with
      | leaf => trivial
      | node => exact vw.trans rd.2.2.1
    · apply ir rd.2.2.2.2.2 _ right
      cases r with
      | leaf => trivial
      | node => exact vw.trans rd.2.2.2.1

/-- The split roots are exactly the decisions at the current level.
Strict order makes the two parts disjoint. Counting the next frontier
as a set preserves sharing, including between different roots. -/
theorem count_step (v : Var) (ds : List BDD) (nd : ds.Nodup)
    (ok : ∀ d ∈ ds, Reduced d ∧ (After v d ∨ hasRoot v d = true)) :
    count ds = (ds.filter (hasRoot v)).length + count (ds.flatMap (children v)) := by
  rw [← nodes_length,← nodes_length (ds.flatMap _),← List.length_append]
  apply same_length (nodes_nodup ds) _ (split_nodes v ds)
  refine List.nodup_append.mpr ⟨nd.sublist List.filter_sublist,nodes_nodup _,?_⟩
  rintro a ha b hb rfl
  obtain ⟨x,hx,hit⟩ := mem_nodes.mp hb
  obtain ⟨d,hd,child⟩ := List.mem_flatMap.mp hx
  obtain ⟨rx,later⟩ := child_later (ok d hd).1 (ok d hd).2 child
  exact strictly_later rx later hit (List.mem_filter.mp ha).2

end Risp.HandlerGroup.SizeChange.ROBDD.Exact
