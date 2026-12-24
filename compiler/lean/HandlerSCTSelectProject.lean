import HandlerSCTSelectEarly
import HandlerSCTSelectMiddle

/-! Project selector decisions by switching all labels off.
For data decisions, identify all nonconstant images of one node. -/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Bank

variable {s : Bank} {a b c d : Env} {xs ys : List Var} {v : Var}

private theorem inheritUse {r : Fn} {u : Env → Env}
    (ok : ∀ a b : Env, (∀ i, i ≠ v → a i = b i) → ∀ i, i ≠ v → u a i = u b i)
    (use : uses (fun a => r (u a)) v) : uses r v := by
  obtain ⟨a,b,e,t⟩ := uses_iff.mp use
  exact uses_iff.mpr ⟨_,_,ok a b e,t⟩

theorem lower (h : Good s) (xs : List Var) (v : Var) :
    (layer [s.guard] (s.index xs) v).length ≤ (layer [s.output] xs v).length := by
  obtain ⟨z,off⟩ := h.zero
  apply cover (layer_nd ..) (fun g r => g = fun y => r (mix s.sel y z)) _ (by grind)
  intro g m
  obtain ⟨⟨p,rfl⟩,u⟩ := singleton.mp m
  have e : slice s.guard (s.index xs) p =
      fun y => slice s.output xs (mix s.sel p z) (mix s.sel y z) := by
    funext y
    unfold slice
    rw [← h.base off]
    congr 1
    funext i
    by_cases t : i ∈ s.sel <;> simp [mix,in_index,t]
  rw [e] at u
  exact ⟨_,singleton.mpr ⟨⟨_,rfl⟩,inheritUse (by
    intro a b eq i ne; simp [mix,eq i ne]) u⟩,e⟩


theorem decode (h : Good s) {w : Env}
    (u : uses (fun y => slice s.output xs a (mix s.sel w y)) v) :
    ∃ c ∈ s.words, same (s.past xs) a c ∧
      (fun y => slice s.output xs a (mix s.sel w y)) = slice (s.label c) (s.args xs) a := by
  let p (y : Env) := mix xs a (mix s.sel w y)
  have fix (y z) (i) (m : i ∈ s.sel) : p y i = p z i := by simp [p,mix,m]
  have pos : ∃ y z, s.output (p y) = true ∧ s.output (p z) = false := by
    obtain ⟨y,z,_,diff⟩ := uses_iff.mp u
    change s.output (p y) ≠ s.output (p z) at diff
    cases e : s.output (p y)
    · exact ⟨z,y,by grind,e⟩
    exact ⟨y,z,e,by grind⟩
  obtain ⟨y,z,yes,no⟩ := pos
  obtain ⟨c,m,eq|⟨e,mark,neg,on⟩⟩ := output_iff.mp yes
  · have := output_yes (a := p z) m (fun i mi => (fix z y i mi).trans (eq i mi))
    rw [no] at this
    contradiction
  refine ⟨_,m,?_,?_⟩
  · intro i mi
    obtain ⟨mc,t⟩ := in_past.mp mi
    exact (mix_left t ..).symm.trans (e i mc)
  funext b
  change s.output (p b) = _
  rw [h.hole m (fun i mi => (fix b y i (core_mem mi)).trans (e i mi)) mark
    ((fix b y _ s.marker).trans neg)]
  apply h.localize c
  intro i mi
  simp [p,mix,in_args,h.disjoint mi]


theorem late (h : Good s) (few : (s.left xs).length ≤ s.q) (v : Var) :
    (layer s.labels (s.args xs) v).length ≤ (layer [s.output] xs v).length := by
  apply cover (layer_nd ..) (fun g r => r ∈ layer [s.output] xs v ∧
    ∃ w, g = fun y => r (mix s.sel w y))
  · intro g m
    obtain ⟨⟨f,mf,a,rfl⟩,u⟩ := layer_mem.mp m
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp mf
    obtain ⟨c,mc,pos,e⟩ := h.address t
    have eq : slice (s.label t) (s.args xs) a =
        fun y => slice s.output xs (s.holeAt c a) (mix s.sel (s.holeAt c a) y) := by
      funext b
      unfold slice
      rw [← e,← h.load mc pos]
      congr 1
      funext i
      by_cases t : i ∈ s.sel <;> simp [holeAt,mix,in_args,t]
    rw [eq] at u
    have mem : slice s.output xs (s.holeAt c a) ∈ layer [s.output] xs v :=
      singleton.mpr ⟨⟨_,rfl⟩,inheritUse (by intro p q l i n; simp [mix,l i n]) u⟩
    exact ⟨_,mem,mem,_,eq⟩
  rintro _ m _ n r ⟨mr,w,rfl⟩ ⟨_,u,rfl⟩
  obtain ⟨⟨a,rfl⟩,_⟩ := singleton.mp mr
  obtain ⟨c,mc,ec,lc⟩ := decode h (layer_mem.mp m).2
  obtain ⟨d,md,ed,ld⟩ := decode h (layer_mem.mp n).2
  have e := h.unique _ (fun _ m => (in_left.mp m).1) few _ mc _ md (by
    intro i mi out
    have p : i ∈ s.past xs := in_past.mpr ⟨mi,Classical.byContradiction fun miss => out (in_left.mpr ⟨mi,miss⟩)⟩
    exact (ec i p).symm.trans (ed i p))
  rw [lc,ld,e]

theorem full (h : Good s) (all : s.sel ⊆ xs) (v : Var) :
    (layer [s.output] xs v).length ≤ (layer s.labels (s.args xs) v).length := by
  classical
  apply size_le (layer_nd ..)
  intro g m
  obtain ⟨⟨a,rfl⟩,u⟩ := singleton.mp m
  have e : slice s.output xs a = fun y => slice s.output xs a (mix s.sel a y) := by
    funext y
    unfold slice
    congr 1
    funext i
    by_cases t : i ∈ s.sel
    · simp [mix,all t]
    simp [mix,t]
  obtain ⟨c,_,_,eq⟩ := decode h (w := a) (a := a) (xs := xs) (v := v) (e ▸ u)
  obtain ⟨t,mt,et⟩ := cube_all s.tags c
  exact layer_mem.mpr ⟨⟨s.label c,List.mem_map.mpr ⟨_,mt,(h.tag _ _ et).symm⟩,_,e.trans eq⟩,u⟩

end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Bank
