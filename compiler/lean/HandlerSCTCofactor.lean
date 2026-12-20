import HandlerSCTLevelCount

/-!
Shannon cofactors for the exact ordering search. Compute both choices
together, stopping at the chosen variable or any later decision. The
cache is local to that variable and shared across both branches.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact

abbrev Pairs := Std.HashMap BDD (BDD × BDD)

def splitAt (v : Var) (d : BDD) (cache : Pairs) : (BDD × BDD) × Pairs :=
  match d with
  | .leaf _ => ((d,d),cache)
  | .node w l r _ =>
    if v = w then ((l,r),cache)
    else if Before v w then ((d,d),cache)
    else match cache[d]? with
      | some hit => (hit,cache)
      | none =>
        let left := splitAt v l cache
        let right := splitAt v r left.2
        let out := (mk w left.1.1 right.1.1,mk w left.1.2 right.1.2)
        (out,right.2.insert d out)

def cofactors (v : Var) (d : BDD) := (splitAt v d ∅).1

@[inline] private def branch (p : BDD × BDD) (b : Bool) := if b then p.2 else p.1

@[inline] def cofactor (v : Var) (b : Bool) (d : BDD) : BDD := branch (cofactors v d) b

private theorem later {u v : Var} {d : BDD} (uv : Before u v) (h : After v d) :
    After u d := by
  cases d with
  | leaf => trivial
  | node => exact uv.trans h

/-- The variable cannot be tested below a later node. -/
theorem eval_after {d : BDD} {v : Var} (h : Reduced d) (a : After v d)
    (f : Var → Bool) (b : Bool) : eval d (assign f v b) = eval d f := by
  induction d with
  | leaf => rfl
  | node w l r stamp il ir =>
    obtain ⟨_,_,al,ar,rl,rr⟩ := h
    have vw : Before v w := a
    have ne : w ≠ v := by
      rintro rfl
      exact vw.asymm vw
    rw [eval,eval,il rl (later vw al),ir rr (later vw ar)]
    simp [assign,ne]

private structure Correct (v : Var) (d : BDD) (p : BDD × BDD) : Prop where
  reduced : ∀ b, Reduced (branch p b)
  ordered : ∀ u, After u d → ∀ b, After u (branch p b)
  truth : ∀ b f, eval (branch p b) f = eval d (assign f v b)

private theorem skip {v : Var} {d : BDD} (h : Reduced d) (a : After v d) :
    Correct v d (d,d) := by
  refine ⟨fun b => ?_, fun u hu b => ?_, fun b f => ?_⟩
  · simpa [branch] using h
  · simpa [branch] using hu
  · simpa [branch] using (eval_after h a f b).symm

private theorem hit {v l r stamp} (h : Reduced (.node v l r stamp)) :
    Correct v (.node v l r stamp) (l,r) := by
  have ⟨_,_,al,ar,rl,rr⟩ := h
  refine ⟨fun b => ?_,fun u hu b => ?_,fun b f => ?_⟩
  · cases b
    · exact rl
    · exact rr
  · cases b
    · exact later hu al
    · exact later hu ar
  · rw [pick h]
    cases b <;> rfl

private theorem rebuild {v w l r stamp a b} (ne : v ≠ w)
    (h : Reduced (.node w l r stamp)) (hl : Correct v l a) (hr : Correct v r b) :
    Correct v (.node w l r stamp) (mk w a.1 b.1,mk w a.2 b.2) := by
  obtain ⟨_,_,al,ar,_,_⟩ := h
  have atBit (bit : Bool) :
      branch (mk w a.1 b.1,mk w a.2 b.2) bit = mk w (branch a bit) (branch b bit) := by
    cases bit <;> rfl
  refine ⟨fun bit => ?_,fun u hu bit => ?_,fun bit f => ?_⟩ <;> rw [atBit]
  · exact mk_reduced (hl.reduced _) (hr.reduced _) (hl.ordered _ al _) (hr.ordered _ ar _)
  · exact after_mk hu (hl.ordered _ al _) (hr.ordered _ ar _)
  · rw [eval_mk,hl.truth,hr.truth,eval]
    simp [assign,Ne.symm ne]

private def Sound (v : Var) (cache : Pairs) :=
  ∀ d out, cache[d]? = some out → Correct v d out

private theorem Sound.insert {v : Var} {cache : Pairs} {d out}
    (h : Sound v cache) (ok : Correct v d out) : Sound v (cache.insert d out) := by
  intro k u found
  simp only [Std.HashMap.getElem?_insert,beq_iff_eq] at found
  split at found
  · rename_i eq
    subst k
    cases found
    exact ok
  · exact h _ _ found

private theorem splitAt_spec (v : Var) {d : BDD} {cache : Pairs}
    (h : Reduced d) (ok : Sound v cache) :
    let out := splitAt v d cache
    Sound v out.2 ∧ Correct v d out.1 := by
  induction d generalizing cache with
  | leaf => exact ⟨ok,skip h trivial⟩
  | node w l r stamp il ir =>
    rw [splitAt]
    split
    · subst w
      exact ⟨ok,hit h⟩
    rename_i ne
    split
    · exact ⟨ok,skip h (by assumption)⟩
    split
    · exact ⟨ok,ok _ _ (by assumption)⟩
    · obtain ⟨left,hl⟩ := il h.2.2.2.2.1 ok
      obtain ⟨right,hr⟩ := ir h.2.2.2.2.2 left
      have valid := rebuild ne h hl hr
      exact ⟨right.insert valid,valid⟩

private theorem cofactors_spec (v : Var) {d : BDD} (h : Reduced d) :
    Correct v d (cofactors v d) :=
  (splitAt_spec v h (cache := ∅) (by simp [Sound])).2

theorem cofactor_reduced (v : Var) (b : Bool) {d : BDD} (h : Reduced d) :
    Reduced (cofactor v b d) :=
  (cofactors_spec v h).reduced b

theorem cofactor_eval (v : Var) (b : Bool) {d : BDD} (h : Reduced d) (f : Var → Bool) :
    eval (cofactor v b d) f = eval d (assign f v b) :=
  (cofactors_spec v h).truth b f

def Depends (d : BDD) (v : Var) := ∃ f, eval d (assign f v false) ≠ eval d (assign f v true)

theorem depends_iff {d : BDD} (h : Reduced d) (v : Var) :
    Depends d v ↔ cofactor v false d ≠ cofactor v true d := by
  constructor
  · rintro ⟨f,ne⟩ eq
    exact ne (by rw [← cofactor_eval v false h,← cofactor_eval v true h,eq])
  · intro ne
    apply Classical.byContradiction
    intro no
    apply ne
    apply canonical (cofactor_reduced v false h) (cofactor_reduced v true h)
    intro f
    rw [cofactor_eval _ _ h,cofactor_eval _ _ h]
    exact Classical.byContradiction fun h => no ⟨f,h⟩


theorem assign_comm {v w : Var} (ne : v ≠ w) (f : Var → Bool) (b c : Bool) :
    assign (assign f w c) v b = assign (assign f v b) w c := by
  funext x
  by_cases h : x = v
  · simp [assign,h,ne]
  · simp [assign,h]

/-- Every reachable decision in a reduced diagram is essential. At a
root, canonicity separates its children. In either subtree, choose the
root bit to reach a witness for the child's dependence. -/
theorem depends_node {w l r stamp} (h : Reduced (.node w l r stamp)) (v : Var) :
    Depends (.node w l r stamp) v ↔ v = w ∨ Depends l v ∨ Depends r v := by
  by_cases eq : v = w
  · subst v
    refine ⟨fun _ => .inl rfl, fun _ => ?_⟩
    apply Classical.byContradiction
    intro no
    apply h.2.1
    apply canonical h.2.2.2.2.1 h.2.2.2.2.2
    intro f
    apply Classical.byContradiction
    intro ne
    exact no ⟨f, by rw [pick h,pick h]; exact ne⟩
  constructor
  · rintro ⟨f,ne⟩
    have unchanged (b : Bool) : assign f v b w = f w := if_neg (Ne.symm eq)
    rw [eval,eval,unchanged,unchanged] at ne
    cases e : f w <;> rw [e] at ne
    · exact .inr (.inl ⟨f,ne⟩)
    · exact .inr (.inr ⟨f,ne⟩)
  · rintro (e | ⟨f,ne⟩ | ⟨f,ne⟩)
    · exact False.elim (eq e)
    · exact ⟨assign f w false, by
        rw [assign_comm eq,assign_comm eq,pick h,pick h]
        exact ne⟩
    · exact ⟨assign f w true, by
        rw [assign_comm eq,assign_comm eq,pick h,pick h]
        exact ne⟩

private def label : BDD → Option Var
  | .leaf _ => none
  | .node w .. => some w

private theorem depends_reach {d : BDD} (h : Reduced d) (v : Var) :
    Depends d v ↔ ∃ z, Reach d z ∧ label z = some v := by
  induction d with
  | leaf => simp [Depends,eval,Reach]
  | node w l r stamp il ir =>
    rw [depends_node h,il h.2.2.2.2.1,ir h.2.2.2.2.2]
    simp only [Reach,or_and_right,exists_or]
    simp [label, eq_comm]

/-- Collect each distinct node once for the whole forest. Sorting the
labels in the original BDD order makes search tie-breaking deterministic. -/
def support (ds : List BDD) : List Var :=
  (Std.HashSet.ofList ((nodes ds).filterMap label)).toList.mergeSort
    (fun a b => decide (¬ Before b a))

theorem support_nodup (ds : List BDD) : (support ds).Nodup :=
  (List.mergeSort_perm _ _).symm.nodup
    (Std.HashSet.distinct_toList.imp fun h eq => Bool.eq_false_iff.mp h (beq_iff_eq.mpr eq))

theorem support_sorted (ds : List BDD) : (support ds).Pairwise Before := by
  have weak : (support ds).Pairwise (fun a b => decide (¬ Before b a) = true) := by
    apply List.pairwise_mergeSort
    · intro a b c
      simp only [decide_eq_true_eq]
      unfold Before
      omega
    · intro a b
      by_cases h : Before b a
      · simp [h.asymm]
      · simp [h]
  refine (weak.and (support_nodup ds)).imp ?_
  intro a b h
  have no : ¬ Before b a := of_decide_eq_true h.1
  exact (trichotomy a b).resolve_right fun r => r.elim h.2 no

theorem support_iff {ds : List BDD} (h : ∀ d ∈ ds, Reduced d) (v : Var) :
    v ∈ support ds ↔ ∃ d ∈ ds, Depends d v := by
  rw [support,List.mem_mergeSort,Std.HashSet.mem_toList,Std.HashSet.mem_ofList,
    List.contains_iff_mem,List.mem_filterMap]
  constructor
  · rintro ⟨z,mem,e⟩
    obtain ⟨d,hd,r⟩ := mem_nodes.mp mem
    exact ⟨d,hd,(depends_reach (h d hd) v).mpr ⟨z,r,e⟩⟩
  · rintro ⟨d,hd,dep⟩
    obtain ⟨z,r,e⟩ := (depends_reach (h d hd) v).mp dep
    exact ⟨z,mem_nodes.mpr ⟨d,hd,r⟩,e⟩

#print axioms depends_iff
#print axioms support_iff
end Risp.HandlerGroup.SizeChange.ROBDD.Exact
