import HandlerSCTCapped

/-!
Fix any tests to a common truth value. On the remaining support, every
decision of the projected forest is paid for in the original forest.
Each discarded test contributes at least one additional decision.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Projection

private def restrict (b : Bool) : List Var → BDD → BDD
  | [], d => d
  | v :: vs, d => restrict b vs (cofactor v b d)

def project (ds : List BDD) (drop : List Var) (b : Bool) : List BDD :=
  (ds.map (restrict b drop)).eraseDups

variable {d e : BDD} {ds es : List BDD} {xs drop : List Var} {v : Var} {b : Bool}

private theorem reduced (h : Reduced d) (drop : List Var) (b : Bool) :
    Reduced (restrict b drop d) := by
  induction drop generalizing d with
  | nil => exact h
  | cons w ws ih => exact ih (cofactor_reduced _ _ h)

private theorem preserved (h : Reduced d) (dep : Depends (restrict b drop d) v) :
    Depends d v ∧ v ∉ drop := by
  induction drop generalizing d with
  | nil => exact ⟨dep,List.not_mem_nil⟩
  | cons w ws ih =>
    obtain ⟨rest,absent⟩ := ih (cofactor_reduced w b h) dep
    obtain ⟨diff,before⟩ := depends_cofactor h w b v rest
    exact ⟨before,by simp [diff,absent]⟩

private theorem restrict_size (h : Reduced d) (drop : List Var) (b : Bool) :
    count [restrict b drop d] ≤ count [d] := by
  induction drop generalizing d with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    exact Nat.le_trans (ih (cofactor_reduced _ _ h)) (Space.cofactor_size _ _ h)

theorem origin (mem : e ∈ project ds drop b) :
    ∃ d ∈ ds, restrict b drop d = e :=
  List.mem_map.mp (List.mem_eraseDups.mp mem)

theorem live (h : Live ds xs) (drop : List Var) (b : Bool) :
    Live (project ds drop b) (support (project ds drop b)) := by
  have red : ∀ e ∈ project ds drop b, Reduced e := by
    intro e mem
    obtain ⟨d,hd,rfl⟩ := origin mem
    exact reduced (h.red d hd) drop b
  exact ⟨unique_list _,red,support_nodup _,support_iff red⟩

theorem subset (h : Live ds xs) (drop : List Var) (b : Bool) :
    support (project ds drop b) ⊆ xs := by
  intro v mem
  obtain ⟨e,he,dep⟩ := ((live h drop b).support v).mp mem
  obtain ⟨d,hd,rfl⟩ := origin he
  exact (h.support v).mpr ⟨d,hd,(preserved (h.red _ hd) dep).1⟩

theorem outside (h : Live ds xs) (drop : List Var) (b : Bool) {v : Var}
    (mem : v ∈ support (project ds drop b)) : v ∉ drop := by
  obtain ⟨e,he,dep⟩ := ((live h drop b).support v).mp mem
  obtain ⟨d,hd,rfl⟩ := origin he
  exact (preserved (h.red _ hd) dep).2

theorem perm (h : Live ds xs) (drop : List Var) (b : Bool) (ys : List Var) (p : ys.Perm xs) :
    let zs := support (project ds drop b)
    (ys.filter (fun v => zs.contains v)).Perm zs := by
  intro zs
  apply List.perm_iff_count.mpr
  intro v
  have nd : (ys.filter (fun v => zs.contains v)).Nodup := (h.perm p).once.filter _
  have eq : v ∈ ys.filter (fun v => zs.contains v) ↔ v ∈ zs := by
    rw [List.mem_filter,List.contains_iff_mem]
    exact ⟨fun hm => hm.2,fun hm => ⟨p.mem_iff.mpr (subset h drop b hm),hm⟩⟩
  rw [nd.count,(live h drop b).once.count]
  simp only [eq,zs]

theorem length_le (ds : List BDD) (drop : List Var) (b : Bool) :
    (project ds drop b).length ≤ ds.length := by
  have le := size_le (unique_list (ds.map (restrict b drop))) (ys := ds.map (restrict b drop))
    (fun _ mem => List.mem_eraseDups.mp mem)
  rwa [List.length_map] at le

theorem size (h : Live ds xs) (drop : List Var) (b : Bool) :
    count (project ds drop b) ≤ ds.length * count ds := by
  refine Nat.le_trans (Space.forest_size ?_) (Nat.mul_le_mul_right _ (length_le ds drop b))
  intro e mem
  obtain ⟨d,hd,rfl⟩ := origin mem
  exact Nat.le_trans (restrict_size (h.red _ hd) drop b) (Space.size_mono hd)

/-- Retained tests commute with all restrictions. For a discarded test
we can follow its fixed branch, even if it also occurs in the mask. -/
private theorem commute (h : Reduced d) (c : Bool) (ok : v ∉ drop ∨ c = b) :
    restrict b drop (cofactor v c d) = cofactor v c (restrict b drop d) := by
  induction drop generalizing d with
  | nil => rfl
  | cons w ws ih =>
    have eq : cofactor w b (cofactor v c d) = cofactor v c (cofactor w b d) := by
      apply canonical (cofactor_reduced _ _ (cofactor_reduced _ _ h))
        (cofactor_reduced _ _ (cofactor_reduced _ _ h))
      intro f
      rw [cofactor_eval _ _ (cofactor_reduced _ _ h),
        cofactor_eval _ _ (cofactor_reduced _ _ h),cofactor_eval _ _ h,cofactor_eval _ _ h]
      by_cases ne : v = w
      · subst w
        rw [ok.resolve_left (by simp)]
      · rw [assign_comm ne]
    rw [restrict,eq,restrict]
    exact ih (cofactor_reduced _ _ h) (ok.imp_left fun miss mem =>
      miss (List.mem_cons_of_mem _ mem))

def Related (ds es : List BDD) (drop : List Var) (b : Bool) : Prop :=
  ∀ e ∈ es, ∃ d ∈ ds, restrict b drop d = e

theorem charge (hd : ∀ d ∈ ds, Reduced d) (nd : es.Nodup)
    (rel : Related ds es drop b) (v : Var) :
    (es.filter (active v)).length ≤ (ds.filter (active v)).length := by
  rw [← List.length_map (as := ds.filter (active v)) (restrict b drop)]
  apply size_le (nd.filter _)
  intro e mem
  obtain ⟨he,on⟩ := List.mem_filter.mp mem
  obtain ⟨d,hd',rfl⟩ := rel e he
  have dep := (depends_iff (reduced (hd _ hd') drop b) v).mpr (of_decide_eq_true on)
  have orig := (preserved (hd _ hd') dep).1
  exact List.mem_map.mpr ⟨d,List.mem_filter.mpr
    ⟨hd',decide_eq_true ((depends_iff (hd _ hd') v).mp orig)⟩,rfl⟩

theorem step (hd : ∀ d ∈ ds, Reduced d) (he : ∀ e ∈ es, Reduced e)
    (rel : Related ds es drop b) (keep : v ∉ drop) :
    Related (advance ds v) (advance es v) drop b := by
  intro z mem
  obtain ⟨e,mem',c,rfl⟩ := (mem_advance he).mp mem
  obtain ⟨d,hd',rfl⟩ := rel e mem'
  exact ⟨_,(mem_advance hd).mpr ⟨d,hd',c,rfl⟩,commute (hd d hd') c (.inl keep)⟩

theorem skip (hd : ∀ d ∈ ds, Reduced d) (he : Live es xs)
    (rel : Related ds es drop b) (gone : v ∉ xs) :
    Related (advance ds v) es drop b := by
  intro e mem
  have off : active v e = false := by
    apply Bool.eq_false_iff.mpr
    intro on
    exact gone ((he.support v).mpr ⟨e,mem,
      (depends_iff (he.red _ mem) v).mpr (of_decide_eq_true on)⟩)
  obtain ⟨d,hd',rfl⟩ := rel e mem
  exact ⟨_,(mem_advance hd).mpr ⟨d,hd',b,rfl⟩,
    (commute (hd d hd') b (.inr rfl)).trans (cofactor_inactive (he.red _ mem) off b)⟩

private theorem simulate (h : Live ds xs) (keep : Var → Bool)
    (he : Live es (xs.filter keep)) (untouched : ∀ v, keep v = true → v ∉ drop)
    (rel : Related ds es drop b) :
    xs.length + problem.cost es (xs.filter keep) ≤ problem.cost ds xs + (xs.filter keep).length := by
  induction xs generalizing ds es with
  | nil => exact Nat.le_refl _
  | cons v xs ih =>
    cases on : keep v with
    | false =>
      have gone : v ∉ (v :: xs).filter keep :=
        fun hv => Bool.noConfusion ((List.mem_filter.mp hv).2.symm.trans on)
      have next := skip h.red he rel gone
      rw [List.filter_cons_of_neg (by simp [on])] at he ⊢
      have tail := ih h.step he next
      obtain ⟨d,hd,dep⟩ := (h.support v).mp List.mem_cons_self
      have act : active v d = true := decide_eq_true ((depends_iff (h.red d hd) v).mp dep)
      have pos : 0 < (ds.filter (active v)).length :=
        List.length_pos_of_mem (List.mem_filter.mpr ⟨hd,act⟩)
      simp only [List.length_cons,Problem.cost,problem_step]
      omega
    | true =>
      rw [List.filter_cons_of_pos on] at he ⊢
      have next := step h.red he.red rel (untouched v on)
      have tail := ih h.step he.step next
      have le := charge h.red he.nd rel v
      simp only [List.length_cons,Problem.cost,problem_step]
      omega

theorem lower (h : Live ds xs) (drop : List Var) (b : Bool) (ys : List Var) (p : ys.Perm xs) :
    let es := project ds drop b
    let zs := support es
    xs.length + problem.cost es (ys.filter (fun v => zs.contains v)) ≤ problem.cost ds ys + zs.length := by
  intro es zs
  have order := perm h drop b ys p
  have le := simulate (h.perm p) (fun v => zs.contains v)
    ((live h drop b).perm order) (fun _ mem => outside h drop b (List.contains_iff_mem.mp mem))
    (fun _ mem => origin mem)
  rwa [p.length_eq,order.length_eq] at le

#print axioms lower
#print axioms live
#print axioms perm
#print axioms subset
#print axioms outside
#print axioms size
#print axioms length_le
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Projection
