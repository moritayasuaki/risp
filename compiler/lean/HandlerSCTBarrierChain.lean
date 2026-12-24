import HandlerSCTBarrierDefs

/-!
Three roots suffice for the large component. Two chains have the
same support and opposite polarities. The extra one-test root costs
one more decision in the input order.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Barrier

private theorem nonzero (b : Bool) (xs : List Var) : chain b xs ≠ .leaf false := by
  induction xs with
  | nil => simp [chain]
  | cons v vs ih => cases b <;> simp [chain,mk,ih,Ne.symm ih]

theorem chain_true (v : Var) (xs : List Var) :
    chain true (v::xs) = .node v (.leaf false) (chain true xs)
      (nodeHash v (.leaf false) (chain true xs)) := by
  simp [chain,mk,Ne.symm (nonzero true xs)]

theorem chain_false (v : Var) (xs : List Var) :
    chain false (v::xs) = .node v (chain false xs) (.leaf false)
      (nodeHash v (chain false xs) (.leaf false)) := by
  simp [chain,mk,nonzero false xs]

private theorem after (b : Bool) {v : Var} {xs : List Var}
    (s : (v::xs).Pairwise Before) : After v (chain b xs) := by
  cases xs with
  | nil => trivial
  | cons w ws =>
    have lt := (List.pairwise_cons.mp s).1 w List.mem_cons_self
    cases b <;> simp only [chain_true,chain_false] <;> exact lt

theorem chain_reduced (b : Bool) {xs : List Var} (s : xs.Pairwise Before) :
    Reduced (chain b xs) := by
  induction xs with
  | nil => trivial
  | cons v vs ih =>
    have reduced := ih (List.pairwise_cons.mp s).2
    cases b
    · rw [chain_false]
      exact ⟨rfl,nonzero false vs,after false s,trivial,reduced,trivial⟩
    · rw [chain_true]
      exact ⟨rfl,(nonzero true vs).symm,trivial,after true s,trivial,reduced⟩

theorem chain_dep (b : Bool) {xs : List Var} (s : xs.Pairwise Before) (v : Var) :
    Depends (chain b xs) v ↔ v ∈ xs := by
  have off (c : Bool) : ¬ Depends (.leaf c) v := by simp [Depends,eval]
  induction xs with
  | nil => simp [chain,off]
  | cons w ws ih =>
    have red := chain_reduced b s
    have tail := ih (List.pairwise_cons.mp s).2
    cases b <;> simp only [chain_true,chain_false] at red ⊢ <;>
      rw [depends_node red] <;> simp [tail,off]

theorem distinct {xs : List Var} (ne : xs ≠ []) :
    chain true xs ≠ chain false xs := by
  cases xs with
  | nil => contradiction
  | cons v vs =>
    rw [chain_true,chain_false]
    exact fun eq => nonzero true vs (BDD.node.inj eq).2.2.1

theorem chain_keep (b : Bool) {v : Var} {xs : List Var} (s : (v::xs).Pairwise Before) :
    cofactor v b (chain b (v::xs)) = chain b xs := by
  apply canonical (cofactor_reduced _ _ (chain_reduced _ s))
    (chain_reduced _ (List.pairwise_cons.mp s).2)
  intro f
  rw [cofactor_eval _ _ (chain_reduced _ s)]
  have red := chain_reduced b s
  cases b <;> simp only [chain_true,chain_false] at red ⊢ <;>
    rw [ROBDD.pick red] <;> rfl

theorem atom_dep (x v : Var) : Depends (atom x) v ↔ v = x := by
  rw [atom,chain_dep true (by simp),List.mem_singleton]

private theorem no_atom (b : Bool) {x : Var} {xs : List Var}
    (s : (x::xs).Pairwise Before) (many : 1 ≤ xs.length) :
    chain b (x::xs) ≠ atom x := by
  cases xs with
  | nil => contradiction
  | cons v vs =>
    have h := (chain_dep b s v).mpr (by simp)
    have ne : v ≠ x := by
      have lt := (List.pairwise_cons.mp s).1 v List.mem_cons_self
      rintro rfl
      exact lt.asymm lt
    intro eq
    rw [eq,atom,chain_dep true (by simp)] at h
    exact ne (List.mem_singleton.mp h)

theorem live {x : Var} {xs : List Var} (s : (x::xs).Pairwise Before) (many : 1 ≤ xs.length) :
    Live (roots x (x::xs)) (x::xs) := by
  have a := no_atom true s many
  have b := no_atom false s many
  have c := distinct (List.cons_ne_nil x xs)
  refine ⟨by simp [roots,a,b,c],?_,?_,?_⟩
  · simp [roots,atom,chain_reduced true s,chain_reduced false s,
      chain_reduced true (show [x].Pairwise Before by simp)]
  · exact s.imp (fun h eq => by subst_vars; exact h.asymm h)
  · intro v
    simp [roots,atom,chain_dep true s,chain_dep false s,
      chain_dep true (show [x].Pairwise Before by simp)]
    grind

private theorem pair_count {xs : List Var} (s : xs.Pairwise Before) :
    count [chain true xs,chain false xs] = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ne := distinct (List.cons_ne_nil x xs)
    have yes := chain_reduced true s
    have no := chain_reduced false s
    have next := ih (List.pairwise_cons.mp s).2
    rw [count_step x _ (by simp [ne]) (by
      intro d hd
      rcases List.mem_cons.mp hd with rfl|hd
      · exact ⟨yes,.inr (by simp [chain_true,hasRoot])⟩
      · obtain rfl := List.mem_singleton.mp hd
        exact ⟨no,.inr (by simp [chain_false,hasRoot])⟩)]
    simp only [chain_true,chain_false,List.filter_cons,hasRoot,decide_true,if_true,
      List.filter_nil,List.length_cons,List.length_nil,List.flatMap_cons,List.flatMap_nil,
      children,List.cons_append,List.nil_append]
    change 2 + count [chain true xs,chain false xs] = _
    rw [next]
    omega

theorem nodes {x : Var} {xs : List Var} (s : (x::xs).Pairwise Before) (many : 1 ≤ xs.length) :
    count (roots x (x::xs)) = 2*(x::xs).length + 1 := by
  have h := live s many
  rw [count_step x _ h.nd (by
    intro d hd
    refine ⟨h.red d hd,.inr ?_⟩
    simp [roots] at hd
    rcases hd with rfl|rfl|rfl <;> simp [atom,chain_true,chain_false,hasRoot])]
  simp only [roots,atom,chain_true,chain_false,List.filter_cons,hasRoot,decide_true,if_true,
    List.filter_nil,List.length_cons,List.length_nil,List.flatMap_cons,List.flatMap_nil,
    children,List.cons_append,List.nil_append]
  change 3 + count [chain true xs,chain false xs] = _
  rw [pair_count (List.pairwise_cons.mp s).2]
  omega

private theorem separated {ds : List BDD} {vs : List Var} {z : Var}
    (large : Live ds vs) (s : (vs ++ [z]).Pairwise Before) :
    Live (ds ++ [atom z]) (vs ++ [z]) ∧
    Independent.Split (ds ++ [atom z]) ds [atom z] (fun v => decide (v ≠ z)) := by
  have nd : (vs ++ [z]).Nodup := s.imp fun h eq => by subst_vars; exact h.asymm h
  have fresh : z ∉ vs := fun hz =>
    (List.nodup_append.mp nd).2.2 z hz z List.mem_cons_self rfl
  have rootsNd : (ds ++ [atom z]).Nodup := by
    refine List.nodup_append.mpr ⟨large.nd,by simp,?_⟩
    intro d hd a ha eq
    obtain rfl := List.mem_singleton.mp ha
    subst d
    exact fresh ((large.support z).mpr ⟨_,hd,(atom_dep z z).mpr rfl⟩)
  have red : Reduced (atom z) := chain_reduced _ (by simp)
  refine ⟨⟨rootsNd,?_,nd,?_⟩,⟨rootsNd,large.nd,by simp,fun _ => List.mem_append,
    large.red,by simpa using red,?_,?_⟩⟩
  · intro d hd
    rcases List.mem_append.mp hd with ha | ha
    · exact large.red d ha
    · exact List.mem_singleton.mp ha ▸ red
  · intro v
    simp only [List.mem_append,List.mem_singleton,large.support,or_and_right,
      exists_or,exists_eq_left,atom_dep]
  · intro d hd v dep
    apply decide_eq_true
    rintro rfl
    exact fresh ((large.support _).mpr ⟨_,hd,dep⟩)
  · intro a ha v dep
    obtain rfl := List.mem_singleton.mp ha
    simp [(atom_dep _ _).mp dep]

theorem forest_live {x z : Var} {xs : List Var}
    (s : ((x::xs) ++ [z]).Pairwise Before) (many : 1 ≤ xs.length) :
    Live (roots x (x::xs) ++ [atom z]) ((x::xs) ++ [z]) :=
  (separated (live (List.pairwise_append.mp s).1 many) s).1

theorem forest_nodes {x z : Var} {xs : List Var}
    (s : ((x::xs) ++ [z]).Pairwise Before) (many : 1 ≤ xs.length) :
    count (roots x (x::xs) ++ [atom z]) = 2*(x::xs).length + 2 := by
  have sorted := (List.pairwise_append.mp s).1
  have large := live sorted many
  obtain ⟨full,split⟩ := separated large s
  have fresh : z ∉ x::xs := fun hz =>
    (List.nodup_append.mp full.once).2.2 z hz z List.mem_cons_self rfl
  have a : (x::xs).filter (fun v => decide (v ≠ z)) = x::xs := by
    exact List.filter_eq_self.mpr fun _ h => decide_eq_true (fun eq => fresh (eq ▸ h))
  have b : (x::xs).filter (fun v => !decide (v ≠ z)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro v hv
    simp [show v ≠ z from fun eq => fresh (eq ▸ hv)]
  have single : Live [atom z] [z] := by
    have sub := (split.live full).2
    rw [List.filter_append,b] at sub
    simpa using sub
  have one : count [atom z] = 1 := by
    rw [count_step z _ single.nd (by
      intro d hd
      refine ⟨single.red d hd,.inr ?_⟩
      obtain rfl := List.mem_singleton.mp hd
      simp [atom,chain_true,hasRoot])]
    simp only [atom,chain_true,List.filter_cons,hasRoot,decide_true,if_true,
      List.filter_nil,List.length_cons,List.length_nil,List.flatMap_cons,List.flatMap_nil,
      children,List.cons_append,List.nil_append]
    rfl
  rw [← baseline full s,split.cost,List.filter_append,List.filter_append,a,b]
  simp [baseline large sorted,baseline single (by simp),nodes sorted many,one]

#print axioms forest_live
#print axioms forest_nodes
#print axioms chain_reduced
#print axioms chain_dep
#print axioms distinct
#print axioms atom_dep
#print axioms chain_keep
#print axioms live
#print axioms nodes

end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Barrier
