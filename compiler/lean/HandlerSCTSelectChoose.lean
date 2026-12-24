import HandlerSCTSelectLoad
import HandlerSCTSelectOrder
import HandlerSCTMemo

/-! Optimize the unmodified guard first. Only then choose the core, marker
and tag coordinates. The optimizer is the existing subset dynamic program. -/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Bank

variable {s : Bank} {a b c d : Env} {xs ys : List Var} {v : Var}

variable {ds : List BDD} {z : Var} {τ σ : List Var}

theorem guard_uses (h : Good s) (mv : v ∈ s.sel) : uses s.guard v := by
  obtain ⟨c,m,_⟩ := h.fill [] (by simp) (Nat.zero_le _) (fun _ => false)
  have hit : s.guard c = true := guard_iff.mpr ⟨_,m,fun _ _ => rfl⟩
  refine uses_iff.mpr ⟨c,assign c v (!c v),by intro i ne; simp [assign,ne],?_⟩
  rw [hit]
  intro e
  obtain ⟨d,md,eq⟩ := guard_iff.mp e.symm
  have sameCore (i) (mi : i ∈ s.core) (ne : i ≠ v) : c i = d i := by
    simpa [assign,ne] using eq i (core_mem mi)
  have cd : c = d := by
    by_cases t : v ∈ s.core
    · exact h.unique [v] (by simpa) h.large.1 _ m _ md
        (fun i mi n => sameCore i mi (fun e => n (by simp [e])))
    exact h.recognize m md fun i mi => sameCore i mi (fun e => t (e ▸ mi))
  subst d
  have := eq v mv
  simp [assign] at this

theorem output_uses (h : Good s) (mv : v ∈ s.tests) : uses s.output v := by
  rcases List.mem_append.mp mv with m|m
  · obtain ⟨z,off⟩ := h.zero
    obtain ⟨a,b,diff,ne⟩ := uses_iff.mp (guard_uses h m)
    exact uses_iff.mpr ⟨mix s.sel a z,mix s.sel b z,
      by intro i nv; simp [mix,diff i nv],by rwa [h.base off,h.base off]⟩
  obtain ⟨t,u⟩ := h.essential v m
  obtain ⟨c,mc,pos,eq⟩ := h.address t
  obtain ⟨a,b,diff,ne⟩ := uses_iff.mp u
  exact uses_iff.mpr ⟨s.holeAt c a,s.holeAt c b,
    by intro i nv; simp [holeAt,mix,diff i nv],by rwa [h.load mc pos,h.load mc pos,eq]⟩

theorem liveOne {vs : List Var} {d : BDD} (red : Reduced d) (nd : vs.Nodup)
    (localize : within (eval d) vs) (active : ∀ v ∈ vs, uses (eval d) v) : Live [d] vs := by
  refine ⟨by simp,by simp [red],nd,?_⟩
  intro v
  simp only [List.mem_singleton,exists_eq_left]
  exact ⟨active v,localize.mem⟩

def tree (f : Fn) : List Var → Env → BDD
  | [], a => .leaf (f a)
  | i::is, a => ROBDD.mk i (tree f is (assign a i false)) (tree f is (assign a i true))

theorem tree_ok (f : Fn) (ordered : xs.Pairwise Before) (a : Env) :
    Reduced (tree f xs a) ∧ (∀ i, (∀ j ∈ xs, Before i j) → After i (tree f xs a)) ∧
    ∀ b, eval (tree f xs a) b = f (mix xs b a) := by
  induction xs generalizing a with
  | nil => simp [tree,eval,Reduced,After,show ∀ b, mix [] b a = a by intro; funext; simp [mix]]
  | cons i is ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ordered
    obtain ⟨rl,al,el⟩ := ih rest (assign a i false)
    obtain ⟨rr,ar,er⟩ := ih rest (assign a i true)
    rw [tree]
    refine ⟨mk_reduced rl rr (al _ first) (ar _ first),
      fun _ e => after_mk (e _ List.mem_cons_self) (al _ first) (ar _ first),?_⟩
    intro b
    rw [eval_mk,el,er]
    cases e : b i <;> simp only [Bool.false_eq_true,↓reduceIte] <;>
      congr 1 <;> funext j <;> by_cases n : j = i <;> simp [mix,assign,n,e]


def testCode (ds : List BDD) (τ : List Var) : Fn := fun a =>
  (codeWords τ (scale ds)).any fun c => matchesAt τ a c

theorem test_eq (h : s.Loaded ds xs z τ σ) (p : σ.Perm τ) : testCode ds τ = s.guard := by
  funext a
  apply Bool.eq_iff_iff.mpr
  unfold testCode
  simp only [guard_iff,List.any_eq_true,match_iff,h.words,h.sel]
  exact ⟨fun ⟨c,m,e⟩ => ⟨_,m,fun i mi => e i (p.subset mi)⟩,
    fun ⟨c,m,e⟩ => ⟨_,m,fun i mi => e i (p.symm.subset mi)⟩⟩

def baseTree (ds : List BDD) (τ : List Var) := tree (testCode ds τ) τ fun _ => false

def choose (ds : List BDD) (τ : List Var) : List Var := (DP.solve [baseTree ds τ] τ).order

def Best (s : Bank) := ∀ ys, ys.Perm s.sel → price [s.guard] s.sel ≤ price [s.guard] ys

theorem selected (live : Live ds xs) (out : z ∉ xs)
    (sat : ∃ f ∈ ds.map eval, ∃ a, f a = true) (nd : τ.Nodup) (sorted : τ.Pairwise Before)
    (len : τ.length = 8192*scale ds) (dis : ∀ v ∈ τ, v ∉ xs ++ [z]) :
    let σ := choose ds τ
    let s := load ds xs z τ σ
    σ.Perm τ ∧ s.Loaded ds xs z τ σ ∧ s.Best := by
  intro σ s
  have first := load_spec live out sat nd len dis (.refl τ)
  have eq := test_eq first (.refl τ)
  have loc : within (testCode ds τ) τ := by
    have e := guard_local (load ds xs z τ τ)
    rw [first.sel,← eq] at e
    exact e
  have rd := tree_ok (testCode ds τ) sorted (fun _ => false)
  have val : eval (baseTree ds τ) = testCode ds τ := by
    funext a
    exact (rd.2.2 a).trans (loc fun _ m => mix_left m ..)

  have ok : Live [baseTree ds τ] τ := by
    apply liveOne (d := baseTree ds τ) rd.1 nd
    · rw [val]; exact loc
    intro v mv
    rw [val,eq]
    exact guard_uses first.good (by rwa [first.sel])
  obtain ⟨perm,cost,minimal⟩ := DP.optimal ok sorted
  have loaded : s.Loaded ds xs z τ σ := load_spec live out sat nd len dis perm
  refine ⟨perm,loaded,?_⟩
  intro ys p
  rw [loaded.sel] at p ⊢
  have py := p.trans perm
  have convert (us : List Var) (pu : us.Perm τ) :
      price [s.guard] us = problem.cost [baseTree ds τ] us := by
    rw [← price_eq ok.nd ok.red (pu.symm.nodup nd),List.map_singleton,val,test_eq loaded perm]
  rw [convert σ perm,convert _ py]
  exact Nat.le_trans (Nat.le_of_eq cost.symm) (minimal _ py)

#print axioms selected
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Bank
