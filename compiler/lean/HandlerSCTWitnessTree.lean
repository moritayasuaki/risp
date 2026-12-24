import HandlerSCTProjection
import HandlerSCTSymmetry

/-!
Reflection for concrete ROBDD examples. Lean's kernel can compute with
trees, lists and decidable equality without evaluating opaque hashes.
The representation lemmas connect each calculation to the production
ROBDD, including its reduced, shared decision count.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact

inductive WitnessTree where
  | leaf (b : Bool)
  | node (v : Var) (l r : WitnessTree)
  deriving DecidableEq

namespace WitnessTree

def bdd : WitnessTree → BDD
  | .leaf b => .leaf b
  | .node v l r => .node v l.bdd r.bdd (nodeHash v l.bdd r.bdd)

def compile : WitnessTree → BDD
  | .leaf b => .leaf b
  | .node v l r => mk v l.compile r.compile

theorem compile_eq {t : WitnessTree} (h : Reduced t.bdd) : t.compile = t.bdd := by
  induction t with
  | leaf => rfl
  | node v l r il ir =>
    rw [bdd] at h
    rw [compile,il h.2.2.2.2.1,ir h.2.2.2.2.2,mk,if_neg h.2.1,bdd]

private def forget : BDD → WitnessTree
  | .leaf b => .leaf b
  | .node v l r _ => .node v (forget l) (forget r)

private theorem roundtrip (t : WitnessTree) : forget t.bdd = t := by
  induction t <;> simp_all [bdd,forget]

private theorem inj {l r : WitnessTree} (h : l.bdd = r.bdd) : l = r := by
  simpa [roundtrip] using congrArg forget h

private def later (v : Var) : WitnessTree → Bool
  | .leaf _ => true
  | .node w .. => decide (Before v w)

def valid : WitnessTree → Bool
  | .leaf _ => true
  | .node v l r => l != r && l.later v && r.later v && l.valid && r.valid

private theorem ordered {v} {t : WitnessTree} (h : t.later v = true) : After v t.bdd := by
  cases t <;> simp_all [later,bdd,After]

theorem reduced {t : WitnessTree} (h : t.valid = true) : Reduced t.bdd := by
  induction t with
  | leaf => trivial
  | node v l r il ir =>
    simp only [valid,Bool.and_eq_true,bne_iff_ne] at h
    obtain ⟨⟨⟨⟨ne,a⟩,b⟩,c⟩,d⟩ := h
    exact ⟨rfl,fun eq => ne (inj eq),ordered a,ordered b,il c,ir d⟩

private def vars : WitnessTree → List Var
  | .leaf _ => []
  | .node v l r => v :: (l.vars ++ r.vars)

private theorem dep {t : WitnessTree} (h : Reduced t.bdd) (v : Var) :
    Depends t.bdd v ↔ v ∈ t.vars := by
  induction t with
  | leaf b => simp [Depends,bdd,eval,vars]
  | node w l r il ir =>
    rw [bdd] at h ⊢
    rw [depends_node h,il h.2.2.2.2.1,ir h.2.2.2.2.2]
    simp [vars]

def uses (xs : List Var) (t : WitnessTree) :=
  t.vars.all xs.contains && xs.all t.vars.contains

theorem live {t : WitnessTree} {xs : List Var} (ok : t.valid = true)
    (vs : t.uses xs) (nd : xs.Nodup) : Live [t.bdd] xs := by
  have h := reduced ok
  refine ⟨by simp,by simpa,nd,?_⟩
  intro v
  simp only [uses,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at vs
  simp [dep h]
  exact ⟨vs.2 v,vs.1 v⟩

def all : WitnessTree → List WitnessTree
  | .leaf _ => []
  | t@(.node _ l r) => t :: (l.all ++ r.all)

private theorem reach (t : WitnessTree) (d : BDD) : Reach t.bdd d ↔ d ∈ t.all.map bdd := by
  induction t with
  | leaf => simp [Reach,bdd,all]
  | node v l r il ir => simp only [bdd,Reach,il,ir,all,List.map_cons,List.map_append,
      List.mem_cons,List.mem_append]

private theorem distinct (ts : List WitnessTree) : ts.eraseDups.Nodup := by
  match ts with
  | [] => simp
  | t :: rest =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups],distinct _⟩
termination_by ts.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem price (t : WitnessTree) : count [t.bdd] = t.all.eraseDups.length := by
  let zs := t.all.eraseDups.map bdd
  have nd : zs.Nodup := by
    suffices ∀ xs : List WitnessTree, xs.Nodup → (xs.map bdd).Nodup from
      this _ (distinct _)
    intro xs h
    induction xs with
    | nil => simp
    | cons x xs ih =>
      obtain ⟨no,nd⟩ := List.nodup_cons.mp h
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih nd⟩
      intro mem
      obtain ⟨y,hy,eq⟩ := List.mem_map.mp mem
      exact no (inj eq ▸ hy)
  have eq : ∀ d, d ∈ nodes [t.bdd] ↔ d ∈ zs := by
    intro d
    simp [mem_nodes,reach,zs]
  rw [← nodes_length]
  have len : zs.length = t.all.eraseDups.length := List.length_map _
  rw [← len]
  exact Nat.le_antisymm (size_le (nodes_nodup _) (fun d => (eq d).mp))
    (size_le nd (fun d => (eq d).mpr))

def make (v : Var) (l r : WitnessTree) := if l = r then l else node v l r

theorem build (v : Var) (l r : WitnessTree) : (make v l r).bdd = mk v l.bdd r.bdd := by
  by_cases h : l = r
  · simp [make,h,mk]
  · simp [make,h,mk,show l.bdd ≠ r.bdd from fun e => h (inj e),bdd]

private def cut (v : Var) (b : Bool) : WitnessTree → WitnessTree
  | .leaf c => .leaf c
  | .node w l r => if v = w then (if b then r else l)
      else make w (l.cut v b) (r.cut v b)

private theorem cut_spec (v : Var) (b : Bool) {t : WitnessTree} (h : Reduced t.bdd) :
    (t.cut v b).bdd = cofactor v b t.bdd ∧
    ∀ w, After w t.bdd → After w (t.cut v b).bdd := by
  induction t with
  | leaf c => exact ⟨by cases b <;> rfl,fun _ _ => trivial⟩
  | node w l r il ir =>
    rw [bdd] at h
    obtain ⟨el,al⟩ := il h.2.2.2.2.1
    obtain ⟨er,ar⟩ := ir h.2.2.2.2.2
    have a := al w h.2.2.1
    have c := ar w h.2.2.2.1
    rw [cut]
    split
    · subst v
      have late : ∀ {t : WitnessTree} {u}, Before u w → After w t.bdd → After u t.bdd := by
        intro t u uw wt
        cases t
        · trivial
        · exact uw.trans wt
      have hit : cofactors w (node w l r).bdd = (l.bdd,r.bdd) := by
        simp [bdd,cofactors,splitAt]
      unfold cofactor
      rw [hit]
      cases b
      · exact ⟨rfl,fun _ uw => late uw h.2.2.1⟩
      · exact ⟨rfl,fun _ uw => late uw h.2.2.2.1⟩
    · rename_i ne
      rw [build]
      have lh := cofactor_reduced v b h.2.2.2.2.1
      have rh := cofactor_reduced v b h.2.2.2.2.2
      rw [← el] at lh
      rw [← er] at rh
      refine ⟨canonical (mk_reduced lh rh a c) (cofactor_reduced v b h) ?_,
        fun _ uw => after_mk uw a c⟩
      intro f
      rw [eval_mk,el,er,cofactor_eval _ _ h.2.2.2.2.1,cofactor_eval _ _ h.2.2.2.2.2,
        bdd,cofactor_eval _ _ h,eval]
      simp [assign,Ne.symm ne]

def restrict : List Var → WitnessTree → WitnessTree
  | [], t => t
  | v :: vs, t => restrict vs (cut v false t)

theorem project (xs : List Var) {t : WitnessTree} (h : Reduced t.bdd) :
    Projection.project [t.bdd] xs false = [(restrict xs t).bdd] := by
  induction xs generalizing t with
  | nil => rfl
  | cons v vs ih =>
    change Projection.project [cofactor v false t.bdd] vs false = _
    rw [← (cut_spec v false h).1]
    exact ih (by rw [(cut_spec v false h).1]; exact cofactor_reduced v false h)

def sym (xs : List Var) (t : WitnessTree) :=
  xs.all fun v => xs.all fun w =>
    v == w || (t.cut v false).cut w true == (t.cut v true).cut w false

theorem symmetric {t : WitnessTree} {xs : List Var} (h : Reduced t.bdd) (ok : sym xs t) :
    Symmetry.check [t.bdd] xs = true := by
  rw [Symmetry.check,List.all_eq_true]
  intro d hd
  obtain rfl := List.mem_singleton.mp hd
  apply List.all_eq_true.mpr
  intro v hv
  apply List.all_eq_true.mpr
  intro w hw
  have given := List.all_eq_true.mp (List.all_eq_true.mp ok _ hv) _ hw
  rw [Bool.or_eq_true,beq_iff_eq,beq_iff_eq] at given ⊢
  refine given.imp_right fun eq => ?_
  have same := congrArg bdd eq
  have good (b) : Reduced (t.cut v b).bdd := by
    rw [(cut_spec v b h).1]
    exact cofactor_reduced v b h
  rwa [(cut_spec w true (good false)).1,(cut_spec w false (good true)).1,
    (cut_spec v false h).1,(cut_spec v true h).1] at same


theorem support_eq {ds : List BDD} {xs : List Var} (h : Live ds xs)
    (sorted : xs.Pairwise Before) : support ds = xs := by
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ a b => (a.asymm b).elim) (support_sorted _) sorted
  apply List.perm_iff_count.mpr
  intro v
  rw [(support_nodup _).count,h.once.count]
  have eq : v ∈ support ds ↔ v ∈ xs := (support_iff h.red v).trans (h.support v).symm
  simp only [eq]


/-- Pure level operations for a concrete order. The proofs identify
them with the same shared frontiers used by the optimizer. -/
def fee (ts : List WitnessTree) (v : Var) :=
  (ts.filter fun t => cut v false t != cut v true t).length

private def children (v : Var) (t : WitnessTree) :=
  let a := cut v false t
  let b := cut v true t
  if a != b then [a,b] else [t]

def next (ts : List WitnessTree) (v : Var) :=
  (ts.flatMap (children v)).eraseDups

def finish (ts : List WitnessTree) : List Var → List WitnessTree
  | [] => ts
  | v :: vs => finish (next ts v) vs

def cost (ts : List WitnessTree) : List Var → Nat
  | [] => 0
  | v :: vs => fee ts v + cost (next ts v) vs

private theorem erase_map (ts : List WitnessTree) :
    ts.eraseDups.map bdd = (ts.map bdd).eraseDups := by
  match ts with
  | [] => rfl
  | t :: rest =>
    rw [List.eraseDups_cons,List.map_cons,List.map_cons,List.eraseDups_cons,
      List.filter_map,erase_map _]
    have eq : (fun b => !(b == t)) = ((fun b => !(b == t.bdd)) ∘ bdd) := by
      funext b
      have iff : b.bdd = t.bdd ↔ b = t := ⟨inj,congrArg bdd⟩
      apply Bool.eq_iff_iff.mpr
      simp [iff]
    rw [eq]
termination_by ts.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem split {ts : List WitnessTree} (h : ∀ d ∈ ts.map bdd, Reduced d) (v : Var) :
    fee ts v = ((ts.map bdd).filter (active v)).length ∧
      (ts.flatMap (children v)).map bdd = (ts.map bdd).flatMap (fork v) := by
  induction ts with
  | nil => exact ⟨rfl,rfl⟩
  | cons t ts ih =>
    have hd := h _ List.mem_cons_self
    obtain ⟨a,b⟩ := ih (fun d mem => h d (List.mem_cons_of_mem _ mem))
    have on : (cut v false t != cut v true t) = active v t.bdd := by
      simp only [active,← (cut_spec v false hd).1,← (cut_spec v true hd).1]
      apply Bool.eq_iff_iff.mpr
      simp only [bne_iff_ne,decide_eq_true_eq]
      exact not_congr ⟨congrArg bdd,inj⟩
    unfold fee at a ⊢
    simp only [List.map_cons,List.filter_cons,List.flatMap_cons,List.map_append,
      children,fork,on,b]
    cases hit : active v t.bdd <;> simp [a,(cut_spec v false hd).1,(cut_spec v true hd).1]

theorem step {ts : List WitnessTree} (h : ∀ d ∈ ts.map bdd, Reduced d) (v : Var) :
    problem.step (ts.map bdd) v = (fee ts v,(next ts v).map bdd) := by
  obtain ⟨a,b⟩ := split h v
  rw [problem_step,next,erase_map,a,b,advance]

theorem finish_eq {ts : List WitnessTree} {xs ys : List Var}
    (h : Live (ts.map bdd) (xs ++ ys)) :
    Space.finish (ts.map bdd) xs = (finish ts xs).map bdd := by
  induction xs generalizing ts with
  | nil => rfl
  | cons v xs ih =>
    have g : Live (next ts v |>.map bdd) (xs ++ ys) := by
      rw [← show (problem.step (ts.map bdd) v).2 = (next ts v).map bdd from congrArg Prod.snd (step h.red v),
        problem_step]
      exact Live.step h
    rw [Space.finish,step h.red,finish]
    exact ih g

theorem cost_eq {ts : List WitnessTree} {xs : List Var} (h : Live (ts.map bdd) xs) :
    problem.cost (ts.map bdd) xs = cost ts xs := by
  induction xs generalizing ts with
  | nil => rfl
  | cons v xs ih =>
    have g : Live (next ts v |>.map bdd) xs := by
      rw [← show (problem.step (ts.map bdd) v).2 = (next ts v).map bdd from congrArg Prod.snd (step h.red v),
        problem_step]
      exact h.step
    rw [Problem.cost,step h.red,cost]
    exact congrArg (_ + ·) (ih g)

end WitnessTree
end Risp.HandlerGroup.SizeChange.ROBDD.Exact
