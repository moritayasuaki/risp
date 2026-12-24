import HandlerSCTProbePool
import HandlerSCTProbeGadget

/-!
Many independent root slots, with a common underlying DAG. Each chain
is already a child of a protected root. Either replacement is also
already a child of a fixed root. Replacing one slot changes which
functions are required as roots, while preserving the shared nodes.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Probe

def marker : Var := (3,none)
def wrap (d : BDD) : BDD := .node marker (.leaf false) d (nodeHash marker (.leaf false) d)
def guards (k : Nat) := (pool k).map wrap
private def suffix (k : Nat) := marker :: tests k
def variables (k : Nat) := gate ++ suffix k
def base (k : Nat) := pool k ++ (fixed ++ guards k)
def change (k i : Nat) (b : Bool) := (base k).set i (bit b)

variable {k i : Nat} {d : BDD} {as bs ds : List BDD}

theorem variables_length (k : Nat) : (variables k).length = k+5 := by
  have len : gate.length = 3 := rfl
  simp only [variables,suffix,List.length_cons,List.length_append,tests_length,len]
  omega

theorem base_length (k : Nat) : (base k).length = 2 * 4^k + 4 := by
  simp only [base,guards,List.length_append,List.length_map,pool_length,fixed_length]
  omega

private theorem late {v : Var} (m : v ∈ suffix k) : 3 ≤ v.1 := by
  rcases List.mem_cons.mp m with rfl | mem
  · exact Nat.le_refl _
  · exact Nat.le_trans (by decide) (above k _ mem)

private theorem suffix_sorted (k : Nat) : (suffix k).Pairwise Before :=
  List.pairwise_cons.mpr ⟨fun v mem => .inl (above k v mem),tests_sorted k⟩

theorem sorted (k : Nat) : (variables k).Pairwise Before :=
  List.pairwise_append.mpr ⟨gate_sorted,suffix_sorted _,fun _ ha _ hb =>
    .inl (Nat.lt_of_lt_of_le (below _ ha) (late hb))⟩

private theorem wrap_red (m : d ∈ pool k) : Reduced (wrap d) := by
  have nonleaf : .leaf false ≠ d := by
    intro eq
    obtain ⟨v,mem⟩ := List.exists_mem_of_length_pos (by rw [tests_length k]; omega)
    have dep := (pool_dep m v).mpr mem
    rw [← eq] at dep
    simp [Depends,eval] at dep
  exact ⟨rfl,nonleaf,trivial,pool_after m,trivial,pool_red m⟩

private theorem wrap_dep (m : d ∈ pool k) (v : Var) :
    Depends (wrap d) v ↔ v ∈ suffix k := by
  unfold wrap
  rw [depends_node (wrap_red m),pool_dep m]
  simp [suffix,Depends,eval]

private theorem guards_nd (k : Nat) : (guards k).Nodup := by
  rw [guards,List.Nodup,List.pairwise_map]
  exact (pool_nodup k).imp fun ne same => ne (BDD.node.inj same).2.2.1

private theorem tail_live (sub : bs.Sublist (pool k)) :
    Live (bs ++ guards k) (suffix k) := by
  have nd : (bs ++ guards k).Nodup := by
    refine List.nodup_append.mpr ⟨(pool_nodup k).sublist sub,guards_nd k,?_⟩
    intro a ha d hd eq
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hd
    subst a
    have mem := (pool_dep (sub.subset ha) marker).mp ((wrap_dep he marker).mpr List.mem_cons_self)
    exact Nat.not_le_of_gt (by decide : marker.1 < 4) (above k marker mem)
  refine ⟨nd,?_,(suffix_sorted k).imp (fun lt eq => by subst_vars; exact lt.asymm lt),?_⟩
  · intro a ha
    rcases List.mem_append.mp ha with mem|mem
    · exact pool_red (sub.subset mem)
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
    exact wrap_red hd
  intro v
  constructor
  · intro mem
    obtain ⟨e,he⟩ := List.exists_mem_of_length_pos
      (show 0 < (pool k).length from (pool_length k).symm ▸ Nat.pow_pos (by decide))
    exact ⟨wrap e,List.mem_append_right _ (List.mem_map_of_mem he),(wrap_dep he v).mpr mem⟩
  · rintro ⟨a,ha,dep⟩
    rcases List.mem_append.mp ha with mem|mem
    · exact List.mem_cons_of_mem _ ((pool_dep (sub.subset mem) v).mp dep)
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp mem
    exact (wrap_dep he v).mp dep

private def front (v : Var) := decide (v.1 < 3)

private theorem combine (a : Live as gate) (nz : ∀ d ∈ as, ∃ v, Depends d v)
    (b : Live bs (suffix k)) (p : ds.Perm (as ++ bs)) :
    Live ds (variables k) ∧ Independent.Split ds as bs front := by
  have left (d) (hd : d ∈ as) (v) (dep : Depends d v) : v.1 < 3 :=
    below v ((a.support v).mpr ⟨d,hd,dep⟩)
  have right (d) (hd : d ∈ bs) (v) (dep : Depends d v) : 3 ≤ v.1 :=
    late ((b.support v).mpr ⟨d,hd,dep⟩)
  have nd : ds.Nodup := by
    apply p.symm.nodup
    refine List.nodup_append.mpr ⟨a.nd,b.nd,?_⟩
    intro d hd e he eq
    subst e
    obtain ⟨v,dep⟩ := nz d hd
    exact Nat.not_le_of_gt (left d hd v dep) (right d he v dep)
  have cover (d : BDD) := (p.mem_iff (a := d)).trans List.mem_append
  refine ⟨⟨nd,fun d hd => ((cover d).mp hd).elim (a.red d) (b.red d),
    (sorted k).imp (fun lt eq => by subst_vars; exact lt.asymm lt),?_⟩,
    ⟨nd,a.nd,b.nd,cover,a.red,b.red,fun d hd v dep => decide_eq_true (left d hd v dep),
      fun d hd v dep => decide_eq_false (Nat.not_lt.mpr (right d hd v dep))⟩⟩
  intro v
  simp only [variables,List.mem_append,a.support,b.support,cover,or_and_right,exists_or]

theorem base_live (k : Nat) : Live (base k) (variables k) := by
  have p : (base k).Perm (fixed ++ (pool k ++ guards k)) := by
    rw [base,← List.append_assoc,← List.append_assoc]
    exact List.perm_append_comm.append_right _
  exact (combine fixed_live (fun d hd => touch false (List.mem_append_left _ hd))
    (tail_live (.refl _)) p).1

private theorem changed_perm (hi : i < 4^k) (b : Bool) :
    (change k i b).Perm ((fixed ++ [bit b]) ++ ((pool k).eraseIdx i ++ guards k)) := by
  have ok : i < (pool k).length := (pool_length k).symm ▸ hi
  have eq : (change k i b) = (pool k).set i (bit b) ++ (fixed ++ guards k) := by
    rw [change,base,List.set_append_left _ _ ok]
  have rep : ((pool k).set i (bit b)).Perm (bit b :: (pool k).eraseIdx i) := by
    rw [List.set_eq_take_append_cons_drop,if_pos ok,List.eraseIdx_eq_take_drop_succ]
    exact List.perm_middle
  rw [eq]
  apply (rep.append_right _).trans
  rw [List.cons_append,← List.append_assoc ((pool k).eraseIdx i) fixed,
    List.append_assoc fixed [bit b],List.singleton_append]
  exact ((List.perm_append_comm.append_right _).cons _).trans
    (by rw [List.append_assoc]; exact List.perm_middle.symm)

private theorem changed_spec (hi : i < 4^k) (b : Bool) :
    Live (change k i b) (variables k) ∧
      Independent.Split (change k i b) (fixed ++ [bit b]) ((pool k).eraseIdx i ++ guards k) front :=
  combine (gate_live b) (fun _ h => touch b h) (tail_live (List.eraseIdx_sublist _ _))
    (changed_perm hi b)

theorem change_live (hi : i < 4^k) (b : Bool) : Live (change k i b) (variables k) :=
  (changed_spec hi b).1

private theorem available {v : BDD} (mem : v ∈ pool k) (path : Reach v d) :
    d ∈ nodes (fixed ++ guards k) :=
  mem_nodes.mpr ⟨wrap v,List.mem_append_right _ (List.mem_map_of_mem mem),
    .inr (.inr path)⟩

/-- All inputs use exactly the same decision DAG. The pool entries
are reachable through the wrappers even when removed from the root list. -/
theorem same_nodes (hi : i < 4^k) (b : Bool) (d : BDD) :
    d ∈ nodes (change k i b) ↔ d ∈ nodes (base k) := by
  have orig : d ∈ nodes (base k) ↔ d ∈ nodes (fixed ++ guards k) := by
    constructor
    · intro hd
      obtain ⟨v,mem,path⟩ := mem_nodes.mp hd
      rcases List.mem_append.mp mem with m | m
      · exact available m path
      · exact mem_nodes.mpr ⟨v,m,path⟩
    · intro hd
      obtain ⟨v,mem,path⟩ := mem_nodes.mp hd
      exact mem_nodes.mpr ⟨v,List.mem_append_right _ mem,path⟩
  rw [orig]
  have p := changed_perm hi b
  constructor
  · intro hd
    obtain ⟨v,mem,path⟩ := mem_nodes.mp hd
    rcases List.mem_append.mp (p.subset mem) with left|right
    · rcases List.mem_append.mp left with m|m
      · exact mem_nodes.mpr ⟨_,List.mem_append_left _ m,path⟩
      obtain rfl := List.mem_singleton.mp m
      obtain ⟨v,hv,e⟩ := present b
      exact mem_nodes.mpr ⟨v,List.mem_append_left _ hv,e.trans path⟩
    · rcases List.mem_append.mp right with m|m
      · exact available ((List.eraseIdx_sublist _ _).subset m) path
      · exact mem_nodes.mpr ⟨_,List.mem_append_right _ m,path⟩
  · intro hd
    obtain ⟨v,mem,path⟩ := mem_nodes.mp hd
    exact mem_nodes.mpr ⟨v,p.symm.subset (by
      simp only [List.mem_append] at mem ⊢
      exact mem.elim (fun h => .inl (.inl h)) (fun h => .inr (.inr h))),path⟩

def Optimal (ds : List BDD) (xs ys : List Var) : Prop :=
  ys.Perm xs ∧ ∀ zs, List.Perm zs xs → problem.cost ds ys ≤ problem.cost ds zs

private theorem filters {ys zs : List Var} (a : ys.Perm gate) (b : zs.Perm (suffix k)) :
    (ys ++ zs).filter front = ys ∧ (ys ++ zs).filter (fun v => !front v) = zs := by
  have yes (v) (m : v ∈ ys) : front v = true := decide_eq_true (below v (a.subset m))
  have no (v) (m : v ∈ zs) : front v = false := decide_eq_false (Nat.not_lt.mpr (late (b.subset m)))
  have a' : ys.filter (fun v => !front v) = [] :=
    List.filter_eq_nil_iff.mpr fun v m => by simp [yes v m]
  have b' : zs.filter (fun v => !front v) = zs :=
    List.filter_eq_self.mpr fun v m => by simp [no v m]
  have off : zs.filter front = [] := List.filter_eq_nil_iff.mpr fun v m => by simp [no v m]
  simp [List.filter_append,List.filter_eq_self.mpr yes,off,a',b']

/-- The optimum order itself must distinguish the two alternatives.
Their minimum costs need not differ. -/
theorem conflict (hi : i < 4^k) (ys : List Var)
    (ok : ∀ b, Optimal (change k i b) (variables k) ys) : False := by
  have perm := (ok false).1
  obtain ⟨lhs,rhs⟩ := filters (List.Perm.refl gate) (List.Perm.refl (suffix k))
  have a : (ys.filter front).Perm gate := by
    have p := perm.filter front
    rw [variables,lhs] at p
    exact p
  have z : (ys.filter fun v => !front v).Perm (suffix k) := by
    have p := perm.filter (fun v => !front v)
    rw [variables,rhs] at p
    exact p
  apply incompatible a
  intro b vs pv
  have cheaper := (ok b).2 _ (pv.append z)
  have split := (changed_spec hi b).2
  obtain ⟨l,r⟩ := filters pv z
  rw [split.cost,split.cost (vs ++ _),l,r] at cheaper
  exact Nat.le_of_add_le_add_right cheaper

#print axioms variables_length
#print axioms base_length
#print axioms sorted
#print axioms base_live
#print axioms change_live
#print axioms same_nodes
#print axioms conflict
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Probe
