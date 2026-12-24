import HandlerSCTSelectPlace

/-! Sum the four layer bounds over *any* interleaving.
The extracted order is a subsequence, so it preserves comparisons. -/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Bank

variable {s : Bank} {a b c d : Env} {xs ys : List Var} {v : Var}

private theorem step {pre : List Var} (p : (pre ++ v::xs).Perm s.tests) :
    ((v::pre) ++ xs).Perm s.tests := List.perm_middle.symm.trans p

private theorem p_le (h : Good s) (pre : List Var) (v : Var) :
    (s.past (v::pre)).length ≤ (s.past pre).length + 1 := by
  apply size_le (ys := v::s.past pre) (List.filter_sublist.nodup h.cnd)
  intro i mi
  simp only [in_past,List.mem_cons] at mi ⊢
  grind

private theorem more (h : Good s) (pre : List Var) (v : Var) :
    (s.left (v::pre)).length ≤ (s.left pre).length := by
  apply size_le (List.filter_sublist.nodup h.cnd)
  intro i mi
  simp only [in_left] at mi ⊢
  grind

private theorem i_yes (m : v ∈ s.sel) (xs : List Var) :
    s.index (v::xs) = v::s.index xs ∧ s.args (v::xs) = s.args xs := by
  simp [index,args,m]

private theorem i_no (m : v ∉ s.sel) (xs : List Var) :
    s.index (v::xs) = s.index xs ∧ s.args (v::xs) = v::s.args xs := by
  simp [index,args,m]

theorem minimum (h : Good s) (pre xs : List Var) :
    sum [s.guard] (s.index pre) (s.index xs) ≤ sum [s.output] pre xs := by
  induction xs generalizing pre with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    have l := ih (v::pre)
    rw [sum]
    by_cases m : v ∈ s.sel
    · rw [(i_yes m _).1] at l
      rw [(i_yes m _).1,sum]
      exact Nat.add_le_add (lower h ..) l
    rw [(i_no m _).1] at l
    rw [(i_no m _).1]
    omega

theorem suffix (h : Good s) (pre xs : List Var) (few : (s.left pre).length ≤ s.q) :
    sum [s.guard] (s.index pre) (s.index xs) + sum s.labels (s.args pre) (s.args xs)
    ≤ sum [s.output] pre xs := by
  induction xs generalizing pre with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    have l := ih (v::pre) (Nat.le_trans (more h _ _) few)
    rw [sum]
    by_cases m : v ∈ s.sel
    · rw [(i_yes m _).1,(i_yes m _).2] at l
      rw [(i_yes m _).1,(i_yes m _).2,sum]
      have := lower h pre v
      omega
    rw [(i_no m _).1,(i_no m _).2] at l
    rw [(i_no m _).1,(i_no m _).2,sum]
    have := late h few v
    omega


private theorem tooSoon (h : Good s) {u : Var} (mu : u ∈ s.data) (pre xs : List Var)
    (p : (pre ++ xs).Perm s.tests) (old : u ∈ pre) (few : (s.past pre).length ≤ s.q) :
    sum [s.guard] (s.index pre) (s.index xs) + 2^s.q ≤ sum [s.output] pre xs := by
  induction xs generalizing pre with
  | nil =>
    have e : s.past pre = s.core := by
      apply List.filter_eq_self.mpr
      intro v m
      have : v ∈ pre ++ [] := p.mem_iff.mpr (List.mem_append_left _ (core_mem m))
      simpa using this
    rw [e] at few
    have := h.large
    omega
  | cons v vs ih =>
    have nd := p.symm.nodup h.nd
    have fresh : v ∉ pre := fun m =>
      (List.nodup_append.mp nd).2.2 v m v List.mem_cons_self rfl
    rw [sum]
    by_cases cross : v ∈ s.core ∧ (s.past pre).length = s.q
    · have le := early h cross.2 mu old cross.1 fresh (List.nodup_append.mp nd).1
      have min := minimum h (v::pre) vs
      rw [(i_yes (core_mem cross.1) _).1] at min
      rw [(i_yes (core_mem cross.1) _).1,sum]
      omega
    have small : (s.past (v::pre)).length ≤ s.q := by
      by_cases m : v ∈ s.core
      · have := p_le h pre v
        have : (s.past pre).length ≠ s.q := fun eq => cross ⟨m,eq⟩
        omega
      apply Nat.le_trans _ few
      apply size_le (List.filter_sublist.nodup h.cnd)
      intro i mi
      simp only [in_past] at mi ⊢
      grind
    have l := ih _ (step p) (List.mem_cons_of_mem _ old) small
    by_cases m : v ∈ s.sel
    · rw [(i_yes m _).1] at l
      rw [(i_yes m _).1,sum]
      have := lower h pre v
      omega
    rw [(i_no m _).1] at l
    rw [(i_no m _).1]
    omega


private theorem prefixCost (h : Good s) {n : Nat} (cheap : 8*n < 2^s.q) (pre xs : List Var)
    (p : (pre ++ xs).Perm s.tests) (sub : pre ⊆ s.sel) :
    sum [s.guard] (s.index pre) (s.index xs) + n < sum [s.output] pre xs ∨
    sum [s.guard] (s.index pre) (s.index xs) + sum s.labels (s.args pre) (s.args xs)
      ≤ sum [s.output] pre xs := by
  induction xs generalizing pre with
  | nil => exact .inr (Nat.le_refl _)
  | cons v vs ih =>
    by_cases m : v ∈ s.sel
    · have l := ih _ (step p) (List.cons_subset.mpr ⟨m,sub⟩)
      rw [(i_yes m _).1,(i_yes m _).2] at l
      rw [(i_yes m _).1,(i_yes m _).2,sum,sum]
      have := lower h pre v
      omega
    have mv : v ∈ s.data := (List.mem_append.mp (show v ∈ s.tests from
      p.mem_iff.mp (List.mem_append_right _ List.mem_cons_self))).resolve_left m
    by_cases small : (s.left pre).length ≤ s.q
    · exact .inr (suffix h _ _ small)
    left
    rw [(i_no m _).1,sum]
    by_cases few : (s.past pre).length ≤ s.q
    · have l := tooSoon h mv _ _ (step p) List.mem_cons_self (by
        apply Nat.le_trans _ few
        apply size_le (List.filter_sublist.nodup h.cnd)
        intro i mi
        have miss : v ∉ s.core := fun x => m (core_mem x)
        simp only [in_past] at mi ⊢
        grind)
      rw [(i_no m _).1] at l
      omega
    have l := minimum h (v::pre) vs
    rw [(i_no m _).1] at l
    have := middle h sub (by omega) (by omega) mv
    omega

theorem parts (h : Good s) (p : xs.Perm s.tests) :
    (s.index xs).Perm s.sel ∧ (s.args xs).Perm s.data := by
  have a : s.index s.sel = s.sel := List.filter_eq_self.mpr (by simp)
  have b : s.index s.data = [] := List.eq_nil_iff_forall_not_mem.mpr
    (fun _ m => h.disjoint (in_index.mp m).1 (in_index.mp m).2)
  have c : s.args s.sel = [] := List.eq_nil_iff_forall_not_mem.mpr (by simp [in_args])
  have d : s.args s.data = s.data := List.filter_eq_self.mpr
    (by intro i mi; simp [h.disjoint mi])
  have t : s.index s.tests = s.sel := by
    unfold tests index
    rw [List.filter_append]
    change s.index s.sel ++ s.index s.data = _
    rw [a,b,List.append_nil]
  have u : s.args s.tests = s.data := by
    unfold tests args
    rw [List.filter_append]
    change s.args s.sel ++ s.args s.data = _
    rw [c,d,List.nil_append]
  exact ⟨t ▸ (show (s.index xs).Perm (s.index s.tests) from p.filter _),
    u ▸ (show (s.args xs).Perm (s.args s.tests) from p.filter _)⟩

theorem project (h : Good s) {n : Nat} (cheap : 8*n < 2^s.q) (p : xs.Perm s.tests) :
    price [s.guard] (s.index xs) + n < price [s.output] xs ∨
    price [s.guard] (s.index xs) + price s.labels (s.args xs) ≤ price [s.output] xs :=
  prefixCost h cheap [] xs p (by simp)

#print axioms project
#print axioms place
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Bank
