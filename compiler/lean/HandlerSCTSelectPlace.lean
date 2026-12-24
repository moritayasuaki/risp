import HandlerSCTSelectProject

/-! No overhead when the core comes first, followed by the marker,
then by the remaining tag tests and finally the data. -/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Bank

variable {s : Bank} {a b c d : Env} {xs ys : List Var} {v : Var}

theorem Good.not_j (h : Good s) (m : v ∈ s.core) : v ≠ s.j :=
  fun e => h.out m (List.mem_cons.mpr (.inl e))

theorem transfer (h : Good s) (sub : xs ⊆ s.core)
    (e : slice s.guard xs a = slice s.guard xs b)
    (y : Env) (yes : slice s.output xs a y = true) :
    slice s.output xs b y = true := by
  obtain ⟨c,m,ok|⟨core,pos,neg,on⟩⟩ := output_iff.mp yes
  · have good : slice s.guard xs b y = true := by rw [← e]; exact guard_iff.mpr ⟨_,m,ok⟩
    obtain ⟨d,md,ed⟩ := guard_iff.mp good
    exact output_yes md ed
  have good : slice s.guard xs b c = true := by
    rw [← e]
    refine guard_iff.mpr ⟨_,m,?_⟩
    intro i _
    by_cases p : i ∈ xs
    · exact (mix_left p ..).trans ((mix_left p ..).symm.trans (core i (sub p)))
    exact mix_right p ..
  obtain ⟨d,md,ed⟩ := guard_iff.mp good
  have tailEq (i) (mi : i ∈ s.tail) : c i = d i := by
    have out : i ∉ xs := fun n => h.out (sub n) mi
    exact (mix_right out ..).symm.trans (ed i (List.mem_append_right _ mi))
  have eq := h.tag c d fun i mi => tailEq i (List.mem_cons_of_mem _ mi)
  have off : s.j ∉ xs := fun t => h.not_j (sub t) rfl
  apply output_iff.mpr
  refine ⟨d,md,.inr ⟨?_,(tailEq _ List.mem_cons_self).symm.trans pos,
    by simpa [mix,off] using neg,?_⟩⟩
  · intro i mi
    rw [← ed _ (core_mem mi)]
    by_cases p : i ∈ xs
    · simp [mix,p]
    simpa [mix,p] using core i mi
  rw [← eq]
  refine Eq.trans (h.localize c (b := mix xs a y) ?_) on
  intro i mi
  have miss : i ∉ xs := fun m => h.disjoint mi (core_mem (sub m))
  simp [mix,miss]

theorem transfer_eq (h : Good s) (sub : xs ⊆ s.core)
    (e : slice s.guard xs a = slice s.guard xs b) :
    slice s.output xs a = slice s.output xs b :=
  funext fun y => Bool.eq_iff_iff.mpr ⟨transfer h sub e y,transfer h sub e.symm y⟩

theorem before_use (h : Good s) (sub : xs ⊆ s.core) (mv : v ∈ s.core)
    (u : uses (slice s.output xs a) v) : uses (slice s.guard xs a) v := by
  apply Classical.byContradiction
  intro no
  have t (y : Env) : slice s.guard xs a (assign y v false) =
      slice s.guard xs a (assign y v true) := Classical.byContradiction fun n => no ⟨y,n⟩
  have fresh := (slice_uses u).2
  have join (b : Bool) (f : Fn) (y : Env) :
      slice f (v::xs) (assign a v b) y = slice f xs a (assign y v b) := by
    unfold slice
    congr 1
    funext i
    by_cases e : i = v <;> simp [mix,assign,e,fresh]
  have eq := transfer_eq h (List.cons_subset.mpr ⟨mv,sub⟩)
    (a := assign a v false) (b := assign a v true) (by
      funext y; rw [join,join,t])
  obtain ⟨y,bad⟩ := u
  exact bad (by rw [← join,← join,eq])


theorem marker_use (h : Good s) (sub : xs ⊆ s.core)
    (u : uses (slice s.output xs a) s.j) : uses (slice s.guard xs a) s.j := by
  have yes : ∃ y, slice s.output xs a y = true := by
    obtain ⟨y,z,_,diff⟩ := uses_iff.mp u
    cases e : slice s.output xs a y
    · exact ⟨z,by grind⟩
    exact ⟨y,e⟩
  obtain ⟨y,ok⟩ := yes
  obtain ⟨c,m,ec⟩ := output_core ok
  have yesC : slice s.guard xs a c = true := by
    refine guard_iff.mpr ⟨_,m,?_⟩
    intro i _
    by_cases p : i ∈ xs
    · simpa [mix,p] using ec i (sub p)
    exact mix_right p ..
  refine uses_iff.mpr ⟨c,assign c s.j (!c s.j),by intro i ne; simp [assign,ne],?_⟩
  rw [yesC]
  intro eq
  obtain ⟨d,md,ed⟩ := guard_iff.mp eq.symm
  have e := h.recognize m md (by
    intro i mi
    rw [← ed i (core_mem mi),← ec i mi]
    by_cases p : i ∈ xs
    · simp [mix,p]
    have := ec i mi
    simpa [mix,p,assign,h.not_j mi] using this)
  subst d
  have := ed _ s.marker
  simp [mix,show s.j ∉ xs from fun t => h.not_j (sub t) rfl,assign] at this

theorem before (h : Good s) (sub : xs ⊆ s.core) (mv : v ∈ s.core ∨ v = s.j) :
    (layer [s.output] xs v).length ≤ (layer [s.guard] xs v).length := by
  apply cover (layer_nd ..) (fun f g => ∃ a, f = slice s.output xs a ∧ g = slice s.guard xs a)
  · intro f m
    obtain ⟨⟨a,rfl⟩,u⟩ := singleton.mp m
    refine ⟨_,singleton.mpr ⟨⟨a,rfl⟩,?_⟩,a,rfl,rfl⟩
    rcases mv with m|rfl
    · exact before_use h sub m u
    exact marker_use h sub u
  rintro _ _ _ _ _ ⟨a,rfl,rfl⟩ ⟨b,rfl,e⟩
  exact transfer_eq h sub e


theorem after (h : Good s) (fix : s.core ⊆ xs) (j : s.j ∈ xs) (mv : v ∈ s.tags) :
    (layer [s.output] xs v).length ≤ (layer [s.guard] xs v).length := by
  classical
  apply size_le (layer_nd ..)
  intro f m
  obtain ⟨⟨a,rfl⟩,u⟩ := singleton.mp m
  suffices slice s.output xs a = slice s.guard xs a from singleton.mpr ⟨⟨a,this⟩,u⟩
  funext y
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro yes
    obtain ⟨c,mc,eq|⟨core,pos,neg,_⟩⟩ := output_iff.mp yes
    · exact guard_iff.mpr ⟨_,mc,eq⟩
    have e (z) : slice s.output xs a z = s.label c (mix xs a z) := by
      apply h.hole mc _ pos
      · simpa [mix,j] using neg
      intro i mi
      simpa [mix,fix mi] using core i mi
    obtain ⟨p,q,diff,ne⟩ := uses_iff.mp u
    apply False.elim
    apply ne
    rw [e,e]
    apply h.localize c
    intro i mi
    have out : i ≠ v := fun eq => h.disjoint mi (eq.symm ▸ tag_mem mv)
    simp [mix,diff i out]
  intro yes
  obtain ⟨c,m,e⟩ := guard_iff.mp yes
  exact output_yes m e


theorem sum_append (fs : List Fn) (xs ys zs : List Var) :
    sum fs xs (ys ++ zs) = sum fs xs ys + sum fs (ys.reverse ++ xs) zs := by
  induction ys generalizing xs with
  | nil => simp [sum]
  | cons v vs ih => simp [sum,ih,Nat.add_assoc]

theorem place (h : Good s) (sub : ys ⊆ s.data) :
    price [s.output] (s.sel ++ ys) ≤ price [s.guard] s.sel + price s.labels ys := by
  have selCost : price [s.output] s.sel ≤ price [s.guard] s.sel := by
    have first (ws pre : List Var) (t : ws ⊆ s.core) (p : pre ⊆ s.core) :
        sum [s.output] pre ws ≤ sum [s.guard] pre ws := by
      induction ws generalizing pre with
      | nil => exact Nat.le_refl _
      | cons w ws ih =>
        obtain ⟨m,r⟩ := List.cons_subset.mp t
        exact Nat.add_le_add (before h p (.inl m)) (ih _ r (List.cons_subset.mpr ⟨m,p⟩))
    have last (ws pre : List Var) (t : ws ⊆ s.tags) (p : s.core ⊆ pre) (j : s.j ∈ pre) :
        sum [s.output] pre ws ≤ sum [s.guard] pre ws := by
      induction ws generalizing pre with
      | nil => exact Nat.le_refl _
      | cons w ws ih =>
        obtain ⟨m,r⟩ := List.cons_subset.mp t
        exact Nat.add_le_add (after h p j m)
          (ih _ r (fun i mi => List.mem_cons_of_mem _ (p mi)) (List.mem_cons_of_mem _ j))
    unfold price sel tail
    rw [sum_append,sum_append,List.append_nil]
    exact Nat.add_le_add (first _ _ (by simp) (by simp))
      (Nat.add_le_add (before h (by intro i m; simpa using m) (.inr rfl))
        (last _ _ (by simp) (fun i m => List.mem_cons_of_mem _ (by simpa)) List.mem_cons_self))
  have dataCost (pre : List Var) (all : s.sel ⊆ pre) :
      sum [s.output] pre ys ≤ sum s.labels (s.args pre) ys := by
    induction ys generalizing pre with
    | nil => exact Nat.le_refl _
    | cons v vs ih =>
      obtain ⟨m,t⟩ := List.cons_subset.mp sub
      have e : s.args (v::pre) = v::s.args pre := by simp [args,h.disjoint m]
      have step := ih t (v::pre) (fun i mi => List.mem_cons_of_mem _ (all mi))
      rw [e] at step
      exact Nat.add_le_add (full h all _) step
  have step := dataCost s.sel.reverse (fun i mi => by simpa)
  have e : s.args s.sel.reverse = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    simp [in_args]
  rw [e] at step
  unfold price
  rw [sum_append,List.append_nil]
  exact Nat.add_le_add selCost step
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Bank
