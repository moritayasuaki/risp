import HandlerSCTBDD

/-!
Shannon Apply with a shared unique table and a table of computed
subproblems. Each recursive call consumes the earlier top variable
from one or both operands. The size measure is proof-only.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD

structure Manager where
  unique : Std.HashMap BDD BDD
  memo : Std.HashMap (Bool × BDD × BDD) BDD

def empty : Manager := ⟨∅,∅⟩

private structure Correct (op : Bool) (a b out : BDD) : Prop where
  reduced : Reduced out
  later : ∀ v, After v a → After v b → After v out
  truth : ∀ f, eval out f = if op then (eval a f && eval b f) else (eval a f || eval b f)

def Good (m : Manager) :=
  (∀ (k d : BDD), m.unique[k]? = some d → d = k) ∧
  (∀ (k : Bool × BDD × BDD) d, m.memo[k]? = some d → Correct k.1 k.2.1 k.2.2 d)

theorem empty_good : Good empty := by simp [Good,empty]

def intern (d : BDD) (m : Manager) : BDD × Manager :=
  match m.unique[d]? with
  | some u => (u,m)
  | none => (d,{ m with unique := m.unique.insert d d })

theorem intern_eq (d : BDD) {m : Manager} (h : Good m) : (intern d m).1 = d := by
  unfold intern
  split
  · exact h.1 _ _ (by assumption)
  · rfl

theorem intern_good (d : BDD) {m : Manager} (h : Good m) : Good (intern d m).2 := by
  unfold intern
  split
  · exact h
  · refine ⟨?_,h.2⟩
    intro k u hit
    simp only [Std.HashMap.getElem?_insert,beq_iff_eq] at hit
    split at hit
    · exact (Option.some.inj hit).symm.trans (by assumption)
    · exact h.1 _ _ hit

private def record (op : Bool) (a b out : BDD) (m : Manager) : BDD × Manager :=
  let (answer,next) := intern out m
  (answer,{ next with memo := next.memo.insert (op,a,b) answer })

private theorem record_spec {op a b out m} (ok : Correct op a b out) (h : Good m) :
    Good (record op a b out m).2 ∧ Correct op a b (record op a b out m).1 := by
  have good := intern_good out h
  simp only [record,intern_eq out h]
  refine ⟨⟨good.1,?_⟩,ok⟩
  intro k u hit
  simp only [Std.HashMap.getElem?_insert,beq_iff_eq] at hit
  split at hit
  · rename_i eq
    cases eq
    cases hit
    exact ok
  · exact good.2 _ _ hit

private inductive Plan where
  | done (answer : BDD)
  | test (v : Var)

private def plan (op : Bool) (a b : BDD) : Plan :=
  if a = b then .done a
  else match a,b with
  | .leaf x,_ => .done (if x = op then b else a)
  | _,.leaf y => .done (if y = op then a else b)
  | .node v ..,.node w .. => .test (if Before v w then v else w)

private def branch (v : Var) (bit : Bool) : BDD → BDD
  | d@(.node w l r _) => if v = w then (if bit then r else l) else d
  | d => d

private theorem descends {op a b v} (test : plan op a b = .test v) (bit : Bool) :
    sizeOf (branch v bit a) + sizeOf (branch v bit b) < sizeOf a + sizeOf b := by
  unfold plan at test
  split at test
  · contradiction
  cases a <;> cases b <;> simp only [Plan.test.injEq] at test <;> try contradiction
  subst v
  split <;> cases bit <;> simp [branch] <;> split <;> (try simp) <;> omega

/-- Binary Apply. A true operator selects intersection and a false
operator selects union. Each cache miss splits on the first variable. -/
def combine (op : Bool) (a b : BDD) (m : Manager) : BDD × Manager :=
  match _test : plan op a b with
  | .done out => intern out m
  | .test v =>
    match m.memo[(op,a,b)]? with
    | some answer => (answer,m)
    | none =>
      let lo := combine op (branch v false a) (branch v false b) m
      let hi := combine op (branch v true a) (branch v true b) lo.2
      record op a b (mk v lo.1 hi.1) hi.2
termination_by sizeOf a + sizeOf b
decreasing_by all_goals exact descends _test _

private theorem done_ok {op a b out} (ra : Reduced a) (rb : Reduced b)
    (done : plan op a b = .done out) : Correct op a b out := by
  unfold plan at done
  split at done
  · rename_i eq
    subst b
    cases done
    exact ⟨ra,fun _ h _ => h,by simp⟩
  cases a with
  | leaf x =>
    cases done
    cases op <;> cases x <;>
      first | exact ⟨ra,fun _ h _ => h,by simp [eval]⟩
            | exact ⟨rb,fun _ _ h => h,by simp [eval]⟩
  | node =>
    cases b with
    | node => contradiction
    | leaf y =>
      cases done
      cases op <;> cases y <;>
        first | exact ⟨ra,fun _ h _ => h,by simp [eval]⟩
              | exact ⟨rb,fun _ _ h => h,by simp [eval]⟩

private def Ready (v : Var) (a : BDD) : Prop :=
  (∀ bit, Reduced (branch v bit a) ∧ After v (branch v bit a)) ∧
    ∀ f : Var → Bool, eval (branch v (f v) a) f = eval a f

private theorem ready_here {v l r s} (h : Reduced (.node v l r s)) :
    Ready v (.node v l r s) := by
  obtain ⟨_,_,al,ar,rl,rr⟩ := h
  constructor
  · intro bit
    cases bit <;> simp [branch,al,ar,rl,rr]
  · intro f
    cases hit : f v <;> simp [branch,eval,hit]

private theorem ready_later {v w l r s} (h : Reduced (.node w l r s))
    (vw : Before v w) : Ready v (.node w l r s) := by
  have ne : v ≠ w := fun eq => vw.asymm (eq ▸ vw)
  simp [Ready,branch,ne,h,After,vw]

private theorem test_ok {op a b v} (ra : Reduced a) (rb : Reduced b)
    (test : plan op a b = .test v) :
    Ready v a ∧ Ready v b ∧ ∀ u, After u a → After u b → Before u v := by
  unfold plan at test
  split at test
  · contradiction
  cases a <;> cases b <;> simp only [Plan.test.injEq] at test <;> try contradiction
  rename_i x l r s y l' r' s' _
  subst v
  split
  · exact ⟨ready_here ra,ready_later rb (by assumption),fun _ h _ => h⟩
  · rename_i no
    rcases (trichotomy x y).resolve_left no with eq | lt
    · subst x
      exact ⟨ready_here ra,ready_here rb,fun _ _ k => k⟩
    · exact ⟨ready_later ra lt,ready_here rb,fun _ _ k => k⟩

private theorem merge_ok {op a b v l r}
    (ar : Ready v a) (br : Ready v b) (first : ∀ u, After u a → After u b → Before u v)
    (low : Correct op (branch v false a) (branch v false b) l)
    (high : Correct op (branch v true a) (branch v true b) r) : Correct op a b (mk v l r) := by
  have al := low.later v (ar.1 false).2 (br.1 false).2
  have ah := high.later v (ar.1 true).2 (br.1 true).2
  refine ⟨mk_reduced low.reduced high.reduced al ah,
    fun u h k => after_mk (first u h k) al ah,?_⟩
  intro f
  rw [eval_mk]
  have agrees (bit : Bool) (d : BDD)
      (ok : Correct op (branch v bit a) (branch v bit b) d) (hit : f v = bit) :
      eval d f = if op then (eval a f && eval b f) else (eval a f || eval b f) := by
    subst bit
    rw [ok.truth,ar.2 f,br.2 f]
  cases hit : f v
  · exact agrees _ _ low hit
  · exact agrees _ _ high hit

private theorem combine_correct (op : Bool) {a b : BDD} {m : Manager}
    (ra : Reduced a) (rb : Reduced b) (h : Good m) :
    Good (combine op a b m).2 ∧ Correct op a b (combine op a b m).1 := by
  induction a, b, m using combine.induct op with
  | case1 a b m out done =>
    rw [combine]
    split <;> rename_i x eq <;> simp [done] at eq
    subst x
    rw [intern_eq out h]
    exact ⟨intern_good out h,done_ok ra rb done⟩
  | case2 a b m v test u hit =>
    rw [combine]
    split <;> rename_i x eq <;> simp [test] at eq
    subst x
    simp only [hit]
    exact ⟨h,h.2 _ _ hit⟩
  | case3 a b m v test miss lo il ih =>
    obtain ⟨ar,br,first⟩ := test_ok ra rb test
    obtain ⟨hl,low⟩ := il (ar.1 false).1 (br.1 false).1 h
    obtain ⟨hh,high⟩ := ih (ar.1 true).1 (br.1 true).1 hl
    rw [combine]
    split <;> rename_i x eq <;> simp [test] at eq
    subst x
    simp only [miss]
    exact record_spec (merge_ok ar br first low high) hh

theorem combine_spec (op : Bool) {a b : BDD} {m : Manager}
    (ra : Reduced a) (rb : Reduced b) (h : Good m) :
    Good (combine op a b m).2 ∧ Reduced (combine op a b m).1 ∧
      ∀ f, eval (combine op a b m).1 f =
        if op then (eval a f && eval b f) else (eval a f || eval b f) := by
  obtain ⟨good,correct⟩ := combine_correct op ra rb h
  exact ⟨good,correct.reduced,correct.truth⟩

#print axioms combine_spec
end Risp.HandlerGroup.SizeChange.ROBDD
