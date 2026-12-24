import HandlerSCTSelectFunction

/-!
At a balanced cut, take q coordinates on the smaller side and
complete their assignments with one fixed tag. Equal charged nodes
permit exchanging the two sides of the cut. Fixing the larger side
then leaves fewer than eight possible completions.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Bank

variable {s : Bank} {a b c d : Env} {xs ys : List Var} {v : Var}


private theorem fibers {α β : Type} (us : List α) (vs : List β) (f : α → β)
    (nd : us.Nodup) (mem : ∀ u ∈ us, f u ∈ vs)
    (few : ∀ b, (us.filter fun u => @decide (f u = b) (Classical.propDecidable _)).length ≤ 8) :
    us.length ≤ vs.length * 8 := by
  classical
  let bucket (b : β) := us.filter fun u => decide (f u = b)
  have cap (bs : List β) : (bs.flatMap bucket).length ≤ bs.length * 8 := by
    induction bs with
    | nil => simp
    | cons b bs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm (bs.length * 8)]
      exact Nat.add_le_add (few _) ih
  apply Nat.le_trans _ (cap vs)
  apply size_le nd
  intro u m
  exact List.mem_flatMap.mpr ⟨_,mem u m,List.mem_filter.mpr ⟨m,by simp⟩⟩

private theorem combine (h : Good s) (pre : xs ⊆ s.sel)
    (mc : c ∈ s.words) (pos : c s.j = true)
    (used : uses (s.label c) v)
    (eq : slice s.output xs (s.holeAt c a) = slice s.output xs (s.holeAt d b)) :
    ∃ w ∈ s.words, same (s.past xs) d w ∧ same (s.left xs) c w := by
  obtain ⟨x,ne⟩ := used
  have yes : ∃ y, s.label c y = true := by
    cases bad : s.label c (assign x v false)
    · exact ⟨_,by simpa [bad] using ne⟩
    · exact ⟨_,bad⟩
  obtain ⟨y,yes⟩ := yes
  have e : mix xs (s.holeAt c a) (s.holeAt c y) = s.holeAt c y := by
    funext i
    by_cases m : i ∈ xs
    · simp [mix,m,holeAt,pre m]
    exact mix_right m ..
  have val : slice s.output xs (s.holeAt d b) (s.holeAt c y) = true := by
    rw [← eq,slice,e,h.load mc pos,yes]
  obtain ⟨w,m,ew⟩ := output_core val
  refine ⟨_,m,?_,?_⟩
  · intro i mi
    obtain ⟨z,t⟩ := in_past.mp mi
    have := ew i z
    rw [mix_left t,hole_core h _ _ i z] at this
    exact this
  intro i mi
  obtain ⟨z,t⟩ := in_left.mp mi
  have := ew i z
  rw [mix_right t,hole_core h _ _ i z] at this
  exact this

theorem before_data (h : Good s) (pre : xs ⊆ s.sel) (mc : c ∈ s.words)
    (pos : c s.j = true) (used : uses (s.label c) v) (z : Env) :
    slice s.output xs (s.holeAt c z) ∈ layer [s.output] xs v := by
  obtain ⟨x,y,ag,diff⟩ := uses_iff.mp used
  have read (t : Env) :
      slice s.output xs (s.holeAt c z) (s.holeAt c t) = s.label c t := by
    rw [← h.load mc pos t,slice]
    apply congrArg s.output
    funext i
    by_cases m : i ∈ xs
    · simp [mix,m,holeAt,pre m]
    exact mix_right m ..
  refine singleton.mpr ⟨⟨_,rfl⟩,uses_iff.mpr ⟨s.holeAt c x,s.holeAt c y,?_,?_⟩⟩
  · intro i n
    simp [holeAt,mix,ag i n]
  rwa [read,read]


theorem partition (s : Bank) (xs : List Var) :
    (s.past xs).length + (s.left xs).length = s.core.length := by
  have := (List.filter_append_perm xs.contains s.core).length_eq
  simpa [past,left] using this

theorem middle (h : Good s) (pre : xs ⊆ s.sel)
    (l : s.q ≤ (s.past xs).length) (r : s.q ≤ (s.left xs).length) (mv : v ∈ s.data) :
    2^s.q ≤ (layer [s.output] xs v).length * 8 := by
  classical
  obtain ⟨t,used⟩ := h.essential v mv
  have split : ∃ A B : List Var, s.q ≤ A.length ∧ s.core.length ≤ 2*B.length ∧
      ((A = s.past xs ∧ B = s.left xs) ∨ (A = s.left xs ∧ B = s.past xs)) := by
    have := partition s xs
    by_cases b : (s.past xs).length ≤ (s.left xs).length
    · exact ⟨_,_,l,by show s.core.length ≤ 2*(s.left xs).length; omega,.inl ⟨rfl,rfl⟩⟩
    exact ⟨_,_,r,by show s.core.length ≤ 2*(s.past xs).length; omega,.inr ⟨rfl,rfl⟩⟩
  obtain ⟨A,B,small,big,side⟩ := split
  have both : A.Sublist s.core ∧ B.Sublist s.core := by
    rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> exact ⟨List.filter_sublist,List.filter_sublist⟩
  let D := A.take s.q
  have sub : D.Sublist A := List.take_sublist ..
  have inside := sub.trans both.1
  have len : D.length = s.q := by simp [D,Nat.min_eq_left small]
  have avail (p : Env) : ∃ c ∈ s.words, same D p c ∧ c s.j = true ∧ uses (s.label c) v := by
    let bits := assign t s.j true
    obtain ⟨c,m,e⟩ := h.fill D inside.subset (Nat.le_of_eq len) (mix s.core p bits)
    have other (i) (mi : i ∈ s.tail) : bits i = c i :=
      (mix_right (show i ∉ s.core from fun x => h.out x mi) ..).symm.trans
        (e i (List.mem_append_right _ mi))
    have label : s.label t = s.label c := h.tag _ _ (by
      intro i mi
      have ne : i ≠ s.j := by
        rintro rfl
        exact (List.nodup_cons.mp (List.nodup_append.mp (List.nodup_append.mp h.nd).1).2.1).1 mi
      simpa [bits,assign,ne] using other i (List.mem_cons_of_mem _ mi))
    refine ⟨_,m,?_,?_,label ▸ used⟩
    · intro i mi
      exact (mix_left (inside.subset mi) ..).symm.trans (e _ (List.mem_append_left _ mi))
    simpa [bits,assign] using (other _ List.mem_cons_self).symm
  let word (p) := (avail p).choose
  have valid (p) : word p ∈ s.words ∧ same D p (word p) ∧ (word p) s.j = true ∧
      uses (s.label (word p)) v := (avail p).choose_spec
  let node (p) := slice s.output xs (s.holeAt (word p) t)
  rw [← len,← cube_length]
  have nd := cube_nd (h.cnd.sublist inside)
  apply fibers _ _ node nd (fun p _ =>
    before_data h pre (valid p).1 (valid p).2.2.1 (valid p).2.2.2 _)
  intro f
  let bucket := (cube D).filter fun p => decide (node p = f)
  change bucket.length ≤ 8
  by_cases empty : bucket = []
  · simp [empty]
  obtain ⟨p,mp⟩ := List.exists_mem_of_ne_nil bucket empty
  apply Nat.le_trans _ (h.few B both.2.subset (h.cnd.sublist both.2) big (word p))
  apply cover (nd.filter _) (fun a c => same D a c)
  · intro a ma
    have eq : node p = node a := (of_decide_eq_true (List.mem_filter.mp mp).2).trans
      (of_decide_eq_true (List.mem_filter.mp ma).2).symm
    have mixAB : ∃ c ∈ s.words, same A (word a) c ∧ same B (word p) c := by
      rcases side with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact combine h pre (valid p).1 (valid p).2.2.1 (valid p).2.2.2 eq
      obtain ⟨c,m,l,r⟩ := combine h pre (valid a).1 (valid a).2.2.1 (valid a).2.2.2 eq.symm
      exact ⟨_,m,r,l⟩
    obtain ⟨c,m,ca,cb⟩ := mixAB
    exact ⟨_,List.mem_filter.mpr ⟨m,match_iff.mpr cb⟩,
      fun i mi => ((valid a).2.1 i mi).trans (ca i (sub.subset mi))⟩
  intro a ma b mb z x y
  exact cube_ext (List.mem_filter.mp ma).1 (List.mem_filter.mp mb).1
    (fun i mi => (x _ mi).trans (y _ mi).symm)

#print axioms middle
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Bank
