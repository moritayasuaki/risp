import HandlerSCTSelectFunction

/-! Only true-marker words can accept a mismatch. -/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Bank

variable {s : Bank} {a b c d : Env} {xs ys : List Var} {v : Var}


private theorem realize (h : Good s) (few : (s.past xs).length ≤ s.q) (a : Env) :
    ∃ c ∈ s.words, same s.sel (mix xs a c) c ∧ c s.j = a s.j := by
  obtain ⟨c,m,e⟩ := h.fill (s.past xs) (fun _ m => (in_past.mp m).1) few a
  refine ⟨_,m,?_,(e _ (List.mem_append_right _ List.mem_cons_self)).symm⟩
  intro v mv
  by_cases t : v ∈ xs
  · rw [mix_left t]
    apply e v
    rcases List.mem_append.mp mv with p|p
    · exact List.mem_append_left _ (in_past.mpr ⟨p,t⟩)
    exact List.mem_append_right _ p
  exact mix_right t ..

private theorem rec_right (h : Good s) (few : (s.past xs).length ≤ s.q) (mc : c ∈ s.words)
    (ok : slice s.output xs b c = true) :
    same s.sel (mix xs b c) c ∨ (c s.j = true ∧ mix xs b c s.j = false) := by
  obtain ⟨d,md,e⟩ := output_iff.mp ok
  have sameD : same s.core (mix xs b c) d := e.elim (fun u i m => u i (core_mem m)) And.left
  have eq := h.unique _ (fun _ m => (in_past.mp m).1) few _ mc _ md (by
    intro i mi n
    have miss : i ∉ xs := fun y => n (in_past.mpr ⟨mi,y⟩)
    exact (mix_right miss b c).symm.trans (sameD _ mi))
  subst d
  exact e.imp_right fun u => ⟨u.2.1,u.2.2.1⟩

private theorem one_way (h : Good s) (few : (s.past xs).length ≤ s.q)
    (eq : slice s.output xs a = slice s.output xs b) (direction : a s.j = true → b s.j = true) :
    same (s.index xs) a b := by
  obtain ⟨c,m,e,mark⟩ := realize h few a
  have yes : slice s.output xs b c = true := by rw [← eq]; exact output_yes m e
  rcases rec_right h few m yes with right | ⟨ha,hb⟩
  · intro i mi
    obtain ⟨mem,t⟩ := in_index.mp mi
    have := (e _ t).trans (right _ t).symm
    simpa only [mix_left mem] using this
  have := direction (mark.symm.trans ha)
  by_cases j : s.j ∈ xs <;> simp [mix,j,this,ha] at hb

theorem identify (h : Good s) (few : (s.past xs).length ≤ s.q)
    (eq : slice s.output xs a = slice s.output xs b) : same (s.index xs) a b := by
  by_cases step : a s.j = true → b s.j = true
  · exact one_way h few eq step
  exact fun i m => (one_way h few eq.symm (by grind) i m).symm

theorem active_core (h : Good s) (few : (s.past xs).length ≤ s.q) (m : v ∈ s.core)
    (unseen : v ∉ xs) (a : Env) : slice s.output xs a ∈ layer [s.output] xs v := by
  obtain ⟨c,mc,e,_⟩ := realize h few a
  let d := assign c v (!c v)
  refine singleton.mpr ⟨⟨a,rfl⟩,uses_iff.mpr ⟨c,d,fun i ne => by simp [d,assign,ne],?_⟩⟩
  intro eq
  have yes : slice s.output xs a d = true := eq.symm.trans (output_yes mc e)
  obtain ⟨w,mw,ew⟩ := output_core yes
  have id := h.unique [v] (by simp [m]) h.large.1 _ mc _ mw (by
    intro i mi no
    have ne : i ≠ v := by simpa using no
    have diff := (e i (core_mem mi)).symm
    have eq := ew i mi
    simp only [mix,d,assign,ne,if_false] at diff eq
    exact diff.trans eq)
  subst w
  have := ew v m
  simp [mix,unseen,d,assign] at this

def ctx (s : Bank) (a b : Env) := mix s.sel a b

private theorem extra (h : Good s) (few : (s.past xs).length ≤ s.q)
    {u : Var} (m : u ∈ s.data) (old : u ∈ xs) :
    ∃ lo hi : Env, ∀ p : Env, p s.j = false →
      slice s.output xs (s.ctx p lo) ≠ slice s.output xs (s.ctx p hi) := by
  obtain ⟨t,used⟩ := h.essential u m
  obtain ⟨lo,hi,ag,ne⟩ := uses_iff.mp used
  refine ⟨lo,hi,?_⟩
  intro p mark
  let w := mix s.core p (assign t s.j true)
  obtain ⟨c,mc,e⟩ := h.fill _ (fun _ m => (in_past.mp m).1) few w
  have out (i) (y : i ∈ s.tail) : i ∉ s.core := fun x => h.out x y
  have pos : c s.j = true :=
    (e _ (List.mem_append_right _ List.mem_cons_self)).symm.trans
      (by simp [w,mix,out _ List.mem_cons_self,assign])
  have tag : s.label c = s.label t := h.tag c t (by
    intro i mi
    have y : i ∈ s.tail := List.mem_cons_of_mem _ mi
    have ne : i ≠ s.j := by
      rintro rfl
      exact (List.nodup_cons.mp (List.nodup_append.mp (List.nodup_append.mp h.nd).1).2.1).1 mi
    exact (e _ (List.mem_append_right _ y)).symm.trans (by simp [w,mix,out _ y,assign,ne]))
  have read (r : Env) (ok : ∀ i, i ≠ u → lo i = r i) :
      slice s.output xs (s.ctx p r) (s.holeAt c lo) = s.label t r := by
    let a := mix xs (s.ctx p r) (s.holeAt c lo)
    have core : same s.core a c := by
      intro i mi
      by_cases x : i ∈ xs
      · have ep := e i (List.mem_append_left _ (in_past.mpr ⟨mi,x⟩))
        simpa [a,ctx,mix,x,core_mem mi,w,mi] using ep
      · exact (mix_right x ..).trans (hole_core h c lo _ mi)
    have neg : a s.j = false := by
      by_cases y : s.j ∈ xs <;> simp [a,mix,y,ctx,marker,mark,hole_j]
    apply (h.hole mc core pos neg).trans
    rw [tag]
    apply h.localize
    intro i mi
    by_cases z : i ∈ xs
    · simp [a,mix,z,ctx,h.disjoint mi]
    have ni : i ≠ u := by rintro rfl; contradiction
    simp [a,mix,z,holeAt,h.disjoint mi,ok _ ni]
  intro eq
  exact ne ((read lo (fun _ _ => rfl)).symm.trans ((congrFun eq _).trans (read hi ag)))

private theorem ctx_id (h : Good s) (few : (s.past xs).length ≤ s.q) {x y}
    (eq : slice s.output xs (s.ctx a x) = slice s.output xs (s.ctx b y)) :
    same (s.index xs) a b := by
  intro i mi
  simpa only [ctx,mix_left (in_index.mp mi).2] using identify h few eq i mi

theorem early (h : Good s) (few : (s.past xs).length = s.q)
    {u : Var} (m : u ∈ s.data) (old : u ∈ xs) (mv : v ∈ s.core)
    (fresh : v ∉ xs) (nd : xs.Nodup) :
    (layer [s.guard] (s.index xs) v).length + 2^s.q ≤ (layer [s.output] xs v).length := by
  classical
  obtain ⟨lo,hi,sep⟩ := extra h (Nat.le_of_eq few) m old
  let row (z p) := slice s.output xs (s.ctx p z)
  have lift : s.past xs ⊆ s.index xs := fun i mem =>
    in_index.mpr ⟨(in_past.mp mem).2,core_mem (in_past.mp mem).1⟩
  have marked (y : Env) (my : y ∈ cube (s.past xs)) : y s.j = false :=
    cube_off my fun hit => h.out (in_past.mp hit).1 List.mem_cons_self
  let l := (cube (s.index xs)).map (row lo)
  let r := (cube (s.past xs)).map (row hi)
  have un : (l ++ r).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨mapped (cube_nd (nd.filter _)) _ (fun a ma b mb eq =>
        cube_ext ma mb (ctx_id h (Nat.le_of_eq few) eq)),
      mapped (cube_nd (h.cnd.filter _)) _ (fun a ma b mb eq =>
        cube_ext ma mb (fun i mi => ctx_id h (Nat.le_of_eq few) eq _ (lift mi))),?_⟩
    intro a ha b hb eq
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp ha
    obtain ⟨y,my,rfl⟩ := List.mem_map.mp hb
    have same' := ctx_id h (Nat.le_of_eq few) eq
    apply sep y (marked y my)
    apply Eq.trans _ eq
    apply slice_eq
    intro i mi
    by_cases t : i ∈ s.sel
    · simpa [ctx,mix,t] using (same' i (in_index.mpr ⟨mi,t⟩)).symm
    simp [ctx,mix,t]
  have sub : l ++ r ⊆ layer [s.output] xs v := by
    intro g mem
    rcases List.mem_append.mp mem with left | right
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp left
      exact active_core h (Nat.le_of_eq few) mv fresh _
    · obtain ⟨x,_,rfl⟩ := List.mem_map.mp right
      exact active_core h (Nat.le_of_eq few) mv fresh _
  have ub : (layer [s.guard] (s.index xs) v).length ≤ (cube (s.index xs)).length := by
    rw [← List.length_map (as := cube (s.index xs)) (slice s.guard (s.index xs))]
    apply size_le (layer_nd ..)
    intro f mem
    obtain ⟨a,rfl⟩ := (singleton.mp mem).1
    obtain ⟨b,mb,e⟩ := cube_all (s.index xs) a
    exact List.mem_map.mpr ⟨b,mb,(slice_eq e _).symm⟩
  apply Nat.le_trans _ (size_le un sub)
  unfold l r
  rw [List.length_append,List.length_map,List.length_map,cube_length (s.past xs),few]
  exact Nat.add_le_add_right ub _

#print axioms early
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Bank
