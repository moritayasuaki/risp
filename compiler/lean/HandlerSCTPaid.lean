import HandlerSCTMatching

/-!
A root that is already paid for can be added without increasing cost.
At each test, any active root must be paid for now because the remaining
tests cannot support it. Its children are then available in the next
forest. Inactive roots carry their existing payment into the suffix.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Paid
open Matching

variable {ds es : List BDD} {ys : List Var} {d : BDD} {v : Var}

private theorem paid_support (h : Live ds ys) (mem : d ∈ paid ds ys)
    (dep : Depends d v) : v ∈ ys := by
  induction ys generalizing ds with
  | nil => contradiction
  | cons w ws ih =>
    rw [paid] at mem
    rcases List.mem_append.mp mem with now | later
    · exact (h.support _).mpr ⟨_,(List.mem_filter.mp now).1,dep⟩
    · exact List.mem_cons_of_mem _ (ih h.step later)

private theorem active_node (rd : Reduced d) (on : active v d = true) :
    (label d).isSome := by
  cases d with
  | node => rfl
  | leaf =>
    obtain ⟨_,diff⟩ := (depends_iff rd v).mpr (of_decide_eq_true on)
    exact (diff rfl).elim

private theorem active_root (h : Live ds (v :: ys)) (g : Live es (v :: ys))
    (sub : decisions es ⊆ paid ds (v :: ys))
    (mem : d ∈ es) (on : active v d = true) : d ∈ ds := by
  have pay := sub (List.mem_filter.mpr ⟨mem,active_node (g.red _ mem) on⟩)
  rw [paid] at pay
  rcases List.mem_append.mp pay with now | later
  · exact (List.mem_filter.mp now).1
  · have dep := (depends_iff (g.red _ mem) v).mpr (of_decide_eq_true on)
    exact ((List.nodup_cons.mp h.once).1 (paid_support h.step later dep)).elim

private theorem pay_step (h : Live ds (v :: ys)) (g : Live es (v :: ys))
    (sub : decisions es ⊆ paid ds (v :: ys)) :
    decisions (advance es v) ⊆ paid (advance ds v) ys := by
  intro c hc
  obtain ⟨mem,node⟩ := List.mem_filter.mp hc
  obtain ⟨d,hd,b,rfl⟩ := (mem_advance g.red).mp mem
  cases on : active v d with
  | true =>
    have hd' := active_root h g sub hd on
    exact (paid_root h.step ((mem_advance h.red).mpr ⟨d,hd',b,rfl⟩) node).1
  | false =>
    rw [cofactor_inactive (g.red d hd) on b] at node ⊢
    have pay := sub (List.mem_filter.mpr ⟨hd,node⟩)
    rw [paid] at pay
    apply (List.mem_append.mp pay).resolve_left
    intro now
    exact Bool.noConfusion ((List.mem_filter.mp now).2.symm.trans on)

theorem monotone (h : Live ds ys) (g : Live es ys) (sub : decisions es ⊆ paid ds ys) :
    problem.cost es ys ≤ problem.cost ds ys := by
  induction ys generalizing es ds with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    have here : (es.filter (active v)).length ≤ (ds.filter (active v)).length := by
      apply size_le (g.nd.filter _)
      intro d mem
      obtain ⟨hd,on⟩ := List.mem_filter.mp mem
      exact List.mem_filter.mpr ⟨active_root h g sub hd on,on⟩
    have later := ih h.step g.step (pay_step h g sub)
    simp only [Problem.cost,problem_step]
    exact Nat.add_le_add here later

theorem subset (h : Live ds ys) (g : Live es ys) (sub : es ⊆ ds) :
    problem.cost es ys ≤ problem.cost ds ys := by
  apply monotone h g
  intro d hd
  obtain ⟨mem,node⟩ := List.mem_filter.mp hd
  exact (paid_root h (sub mem) node).1

theorem «include» (h : Live ds ys) (g : Live (d :: ds) ys) (mem : d ∈ paid ds ys) :
    problem.cost (d :: ds) ys ≤ problem.cost ds ys := by
  apply monotone h g
  intro e he
  obtain ⟨hd,node⟩ := List.mem_filter.mp he
  rcases List.mem_cons.mp hd with rfl | hd
  · exact mem
  · exact (paid_root h hd node).1

#print axioms monotone
#print axioms subset
#print axioms «include»

end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Paid
