import HandlerSCTSelectChoose
import HandlerSCTSelectRoot
import HandlerSCTSelectFlag

/-! The selector as a single live reduced query, with both cost
inequalities. The threshold is unused by the optimization reduction. -/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Bank

variable {s : Bank} {a b c d : Env} {xs ys : List Var} {v : Var}

open SingleTime SingleCompose SelectFlag
variable {ds : List BDD} {τ σ : List Var} {z : Var} {q : PolyQuery}

structure Linked (s : Bank) (ds : List BDD) (xs : List Var) (z : Var) (q : PolyQuery) : Prop where
  live : Live ds xs
  out : z ∉ xs
  sat : ∃ f ∈ ds.map eval, ∃ a, f a = true
  load : ∃ τ σ, s.Loaded ds xs z τ σ
  best : s.Best
  perm : q.tests.Perm s.tests
  value : eval q.root = s.output

namespace Linked
variable (l : Linked s ds xs z q)
include l

theorem cost (p : ys.Perm q.tests) :
    problem.cost [q.root] ys = price [s.output] ys := by
  rw [← price_eq q.live.nd q.live.red (p.symm.nodup q.live.once),List.map_singleton,l.value]

theorem upper (us : List Var) (p : us.Perm xs) :
    ∃ zs, zs.Perm q.tests ∧ problem.cost [q.root] zs ≤
      price [s.guard] s.sel + 1 + problem.cost ds us := by
  obtain ⟨_,_,h⟩ := l.load
  have data : (us ++ [z]).Perm s.data := h.data.symm ▸ p.append_right [z]
  have all : (s.sel ++ (us ++ [z])).Perm q.tests := (data.append_left s.sel).trans l.perm.symm
  refine ⟨_,all,?_⟩
  rw [l.cost all]
  have t := place h.good data.subset
  rw [h.price] at t
  have step := gate_price_upper l.live l.out p
  rw [price_eq l.live.nd l.live.red (p.symm.nodup l.live.once)] at step
  omega

theorem extract (zs : List Var) (p : zs.Perm q.tests) :
    price [s.guard] s.sel + 1 + count ds < problem.cost [q.root] zs ∨
    ∃ ys, ys.Perm xs ∧ price [s.guard] s.sel + 1 + problem.cost ds ys ≤
      problem.cost [q.root] zs ∧ ys.Sublist zs := by
  obtain ⟨_,_,h⟩ := l.load
  have all := p.trans l.perm
  obtain ⟨index,data⟩ := parts h.good all
  have min := l.best _ index
  rw [h.data] at data
  rw [l.cost p]
  rcases project h.good h.bound all with expensive|low
  · left; omega
  have exactData := gate_perm l.out data
  refine .inr ⟨_,exactData,?_,List.filter_sublist.trans List.filter_sublist⟩
  rw [h.price] at low
  have step := gate_price_lower l.live l.out l.sat data
  rw [price_eq l.live.nd l.live.red (exactData.symm.nodup l.live.once)] at step
  omega

noncomputable def wrap : Wrapped ds xs where
  q := q
  guardCost := price [s.guard] s.sel
  place := l.upper
  project := by
    intro zs p
    exact (l.extract zs p).imp_right (fun ⟨ys,m,c,_⟩ => ⟨ys,m,c⟩)

theorem track (names : pivot ∈ xs ∧ flag ∈ xs) : TracksRoot l.wrap := by
  intro zs p
  rcases l.extract zs p with high|⟨ys,m,c,e⟩
  · exact Or.inl high
  exact .inr ⟨ys,m,c,precedes_sublist e (p.symm.nodup q.live.once)
    (m.mem_iff.mpr names.1) (m.mem_iff.mpr names.2)⟩

end Linked


structure Storage (ds : List BDD) (xs : List Var) where
  z : Var
  τ : List Var
  pre : List Var
  ys : List Var
  live : Live ds xs
  sat : ∃ f ∈ ds.map eval, ∃ a, f a = true
  out : z ∉ xs
  nd : τ.Nodup
  order : τ.Pairwise Before
  len : τ.length = 8192*scale ds
  dis : ∀ v ∈ τ, v ∉ xs ++ [z]
  hd : z ∈ pre
  incl : τ ⊆ pre
  perm : (pre ++ ys).Perm (τ ++ (xs ++ [z]))
  sorted : (pre ++ ys).Pairwise Before

namespace Storage
variable (a : Storage ds xs)

def bank : Bank := load ds xs a.z a.τ (choose ds a.τ)

theorem ready : (choose ds a.τ).Perm a.τ ∧
    a.bank.Loaded ds xs a.z a.τ (choose ds a.τ) ∧ a.bank.Best :=
  selected a.live a.out a.sat a.nd a.order a.len a.dis

theorem order_perm : (a.pre ++ a.ys).Perm a.bank.tests := by
  unfold tests
  rw [a.ready.2.1.data,a.ready.2.1.sel]
  exact a.perm.trans (a.ready.1.symm.append_right _)

theorem correct : Reduced (a.bank.root ds a.z a.pre) ∧
    eval (a.bank.root ds a.z a.pre) = a.bank.output := by
  apply root_spec a.ready.2.1 a.live a.hd _ a.order_perm a.sorted
  rw [a.ready.2.1.sel]
  exact List.Subset.trans a.ready.1.subset a.incl

def query : PolyQuery where
  root := a.bank.root ds a.z a.pre
  tests := a.pre ++ a.ys
  bound := 0
  sorted := a.sorted
  cap := Nat.zero_le _
  live := by
    have h := a.ready.2.1.good
    apply Live.perm _ a.order_perm
    apply liveOne a.correct.1 h.nd
    · rw [a.correct.2]; exact h.output_local
    rw [a.correct.2]
    exact fun _ m => output_uses h m

theorem linked : Linked a.bank ds xs a.z a.query :=
  ⟨a.live,a.out,a.sat,⟨_,_,a.ready.2.1⟩,a.ready.2.2,a.order_perm,a.correct.2⟩

theorem contains (v : Var) (m : v ∈ xs) : v ∈ a.query.tests :=
  a.perm.mem_iff.mpr (List.mem_append_right _ (List.mem_append_left _ m))

theorem length : a.query.tests.length = 8192*scale ds + 1 + xs.length := by
  change (a.pre ++ a.ys).length = _
  rw [a.perm.length_eq,List.length_append,List.length_append,a.len]
  simp only [List.length_cons,List.length_nil]
  omega

theorem size : count [a.query.root] + 1 ≤ 2^a.pre.length * (count ds + 1) :=
  root_size _ a.live _ _

end Storage

#print axioms Storage.linked
#print axioms Linked.track
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Bank
