import HandlerSCTBranchBound
import HandlerSCTCofactor

/-!
Charge one decision for each distinct residual function that depends on
the next variable. The resulting cofactors form the next residual forest.
Every remaining support variable needs a decision. Each distinct nonterminal
root also needs a decision. The bounds may share nodes, so use their maximum.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact

def active (v : Var) (d : BDD) : Bool :=
  decide (cofactor v false d ≠ cofactor v true d)

def fork (v : Var) (d : BDD) : List BDD :=
  if active v d then [cofactor v false d,cofactor v true d] else [d]

def advance (ds : List BDD) (v : Var) : List BDD :=
  (ds.flatMap (fork v)).eraseDups

/-- Compute both children and the level charge in one pass. -/
private def splitLevel (v : Var) : List BDD → Nat → List BDD → Nat × List BDD
  | [],n,rev => (n,rev.reverse)
  | d :: ds,n,rev =>
    let pair := cofactors v d
    if pair.1 = pair.2 then splitLevel v ds n (d :: rev)
    else splitLevel v ds (n+1) (pair.2 :: pair.1 :: rev)

private theorem splitLevel_eq (v : Var) (ds : List BDD) (n : Nat) (rev : List BDD) :
    splitLevel v ds n rev =
      (n + (ds.filter (active v)).length,rev.reverse ++ ds.flatMap (fork v)) := by
  induction ds generalizing n rev with
  | nil => simp [splitLevel]
  | cons d ds ih =>
    rw [splitLevel]
    change (if cofactor v false d = cofactor v true d then _ else _) = _
    by_cases same : cofactor v false d = cofactor v true d
    · simp [same,active,fork,ih]
    · simp [same,active,fork,ih]
      exact ⟨by omega,rfl,rfl⟩

private def nonterminal : BDD → Bool
  | .leaf _ => false
  | .node .. => true

def problem : Problem (List BDD) where
  step ds v :=
    let level := splitLevel v ds 0 []
    (level.1,level.2.eraseDups)
  bound ds xs := max xs.length (ds.countP nonterminal)

theorem problem_step (ds : List BDD) (v : Var) :
    problem.step ds v = ((ds.filter (active v)).length,advance ds v) := by
  simp [problem,splitLevel_eq,advance]

structure Live (ds : List BDD) (xs : List Var) : Prop where
  nd : ds.Nodup
  red : ∀ d ∈ ds, Reduced d
  once : xs.Nodup
  support : ∀ v, v ∈ xs ↔ ∃ d ∈ ds, Depends d v

theorem unique_list (ds : List BDD) : ds.eraseDups.Nodup := by
  match ds with
  | [] => simp
  | d :: rest =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups],unique_list _⟩
termination_by ds.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem Live.perm {ds xs ys} (h : Live ds xs) (p : ys.Perm xs) : Live ds ys :=
  ⟨h.nd,h.red,p.symm.nodup h.once,fun v => p.mem_iff.trans (h.support v)⟩

theorem depends_cofactor {d : BDD} (h : Reduced d) (v : Var) (b : Bool) (w : Var) :
    Depends (cofactor v b d) w → w ≠ v ∧ Depends d w := by
  rintro ⟨f,diff⟩
  rw [cofactor_eval _ _ h,cofactor_eval _ _ h] at diff
  have ne : w ≠ v := by
    rintro rfl
    apply diff
    congr 1
    funext x
    by_cases e : x = w <;> simp [assign,e]
  exact ⟨ne,assign f v b,by rw [assign_comm ne,assign_comm ne]; exact diff⟩

private theorem assign_get (f : Var → Bool) (v : Var) : assign f v (f v) = f := by
  funext x
  by_cases e : x = v <;> simp [assign,e]

theorem cofactor_inactive {d : BDD} {v : Var} (h : Reduced d) (off : active v d = false)
    (b : Bool) : cofactor v b d = d := by
  have eq : cofactor v false d = cofactor v true d := by simpa [active] using off
  apply canonical (cofactor_reduced v b h) h
  intro f
  have same : cofactor v b d = cofactor v (f v) d := by
    cases b <;> cases f v <;> simp [eq]
  rw [same,cofactor_eval _ _ h,assign_get]

theorem mem_fork {d e : BDD} {v : Var} (h : Reduced d) :
    e ∈ fork v d ↔ ∃ b, e = cofactor v b d := by
  cases on : active v d
  · simp [fork,on,cofactor_inactive h on]
  · simp [fork,on,Bool.exists_bool]

theorem mem_advance {ds : List BDD} {v : Var} {e : BDD} (red : ∀ d ∈ ds, Reduced d) :
    e ∈ advance ds v ↔ ∃ d ∈ ds, ∃ b, e = cofactor v b d := by
  rw [advance,List.mem_eraseDups,List.mem_flatMap]
  exact exists_congr fun d => and_congr_right fun hd => mem_fork (red d hd)

/-- A witness for an unchosen variable survives on at least one branch.
Take the branch picked by the witness itself. -/
private theorem survives {d : BDD} {w v : Var} (h : Reduced d) (ne : w ≠ v) :
    Depends d w → ∃ b, Depends (cofactor v b d) w := by
  rintro ⟨f,diff⟩
  refine ⟨f v,f,?_⟩
  rw [cofactor_eval _ _ h,cofactor_eval _ _ h,assign_comm ne.symm,assign_comm ne.symm,assign_get]
  exact diff

theorem Live.step {ds v xs} (h : Live ds (v :: xs)) : Live (advance ds v) xs := by
  obtain ⟨fresh,once⟩ := List.nodup_cons.mp h.once
  refine ⟨unique_list _,?_,once,?_⟩
  · intro e he
    obtain ⟨d,hd,b,rfl⟩ := (mem_advance h.red).mp he
    exact cofactor_reduced _ _ (h.red d hd)
  · intro w
    constructor
    · intro hw
      have ne : w ≠ v := fun eq => fresh (eq ▸ hw)
      obtain ⟨d,hd,dep⟩ := (h.support w).mp (List.mem_cons_of_mem _ hw)
      obtain ⟨b,still⟩ := survives (h.red d hd) ne dep
      exact ⟨_,(mem_advance h.red).mpr ⟨d,hd,b,rfl⟩,still⟩
    · rintro ⟨e,he,dep⟩
      obtain ⟨d,hd,b,rfl⟩ := (mem_advance h.red).mp he
      obtain ⟨ne,orig⟩ := depends_cofactor (h.red d hd) v b w dep
      exact (List.mem_cons.mp ((h.support w).mpr ⟨d,hd,orig⟩)).resolve_left ne

/-- Each level contributes at least one node, regardless of the ordering. -/
theorem Live.lower {ds xs} (h : Live ds xs) : xs.length ≤ problem.cost ds xs := by
  induction xs generalizing ds with
  | nil => exact Nat.zero_le _
  | cons v xs ih =>
    obtain ⟨d,hd,dep⟩ := (h.support v).mp List.mem_cons_self
    have on : active v d = true := decide_eq_true ((depends_iff (h.red d hd) v).mp dep)
    have pos : 0 < (ds.filter (active v)).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨hd,on⟩)
    have tail := ih h.step
    rw [Problem.cost,problem_step,List.length_cons]
    change xs.length + 1 ≤ (ds.filter (active v)).length + problem.cost (advance ds v) xs
    omega

private theorem length_of_subset {ds es : List BDD} (nd : ds.Nodup) (sub : ds ⊆ es) :
    ds.length ≤ es.length := by
  induction ds generalizing es with
  | nil => exact Nat.zero_le _
  | cons d ds ih =>
    have perm := List.perm_cons_erase (sub List.mem_cons_self)
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    rw [perm.length_eq,List.length_cons,List.length_cons]
    apply Nat.succ_le_succ
    apply ih tail
    intro e he
    have ne : e ≠ d := fun eq => fresh (eq ▸ he)
    exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ he))

/-- Each distinct nonterminal root is either charged now or carried over
unchanged to the next level, where it must still be paid for. -/
private theorem Live.width {ds xs} (h : Live ds xs) :
    (ds.filter nonterminal).length ≤ problem.cost ds xs := by
  induction xs generalizing ds with
  | nil =>
    have empty : ds.filter nonterminal = [] := by
      rw [List.filter_eq_nil_iff]
      intro d hd
      cases d with
      | leaf => simp [nonterminal]
      | node v l r s =>
        have dep := (depends_node (h.red _ hd) v).mpr (.inl rfl)
        exact False.elim (List.not_mem_nil ((h.support v).mpr ⟨_,hd,dep⟩))
    rw [empty]
    exact Nat.zero_le _
  | cons v xs ih =>
    have sub : ds.filter nonterminal ⊆
        ds.filter (active v) ++ (advance ds v).filter nonterminal := by
      intro d hd
      obtain ⟨mem,nonleaf⟩ := List.mem_filter.mp hd
      rw [List.mem_append]
      cases on : active v d
      · exact .inr (List.mem_filter.mpr ⟨(mem_advance h.red).mpr
          ⟨d,mem,false,(cofactor_inactive (h.red d mem) on false).symm⟩,nonleaf⟩)
      · exact .inl (List.mem_filter.mpr ⟨mem,on⟩)
    have le := length_of_subset (h.nd.filter _) sub
    rw [List.length_append] at le
    rw [Problem.cost,problem_step]
    exact Nat.le_trans le (Nat.add_le_add_left (ih h.step) _)

theorem Live.bound {ds xs ys} (h : Live ds xs) (perm : ys.Perm xs) :
    problem.bound ds xs ≤ problem.cost ds ys := by
  change max xs.length (ds.countP nonterminal) ≤ problem.cost ds ys
  rw [List.countP_eq_length_filter,← perm.length_eq,Nat.max_le]
  exact ⟨(h.perm perm).lower,(h.perm perm).width⟩

theorem live_optimal {ds xs} (h : Live ds xs) :
    let a := problem.solve ds xs
    a.order.Perm xs ∧ a.cost = problem.cost ds a.order ∧
      ∀ ys, ys.Perm xs → a.cost ≤ problem.cost ds ys := by
  apply problem.optimal_of ds xs Live h
  · intro t v ys zs live perm
    rw [problem_step]
    exact (live.perm perm).step
  · exact fun _ _ _ live perm => live.bound perm

#print axioms problem_step
#print axioms Live.step
#print axioms Live.bound
#print axioms live_optimal

end Risp.HandlerGroup.SizeChange.ROBDD.Exact
