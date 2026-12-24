import HandlerSCTFrontier
import HandlerSCTCycles

/-!
Prune nonrecurring edges, then close the remaining graphs by
extending the frontier. Only the proof refers to full saturation.
-/
namespace Risp.HandlerGroup.SizeChange

def run (base : List Graph) : Frontier.Result :=
  Frontier.run (cyclic base)

def optimize (base : List Graph) : Option (List Graph) :=
  (run base).outcome

theorem pruned_subset (base : List Graph) :
    saturate (cyclic base) ⊆ saturate base := by
  intro g hg
  exact saturate_induction (base := cyclic base) (P := fun a => a ∈ saturate base)
    (fun _ ha => mem_saturate (cyclic_subset base ha))
    (fun _ _ ha hb ends => saturate_closed base ha hb ends) g hg

/-- Only self-graphs can fail the idempotence criterion. Pruning
preserves all of them, and introduces no new paths. -/
theorem prune_eq (base : List Graph) :
    (saturate (cyclic base)).all passes = (saturate base).all passes := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  constructor
  · intro ok g hg
    by_cases loop : g.src = g.dst
    · exact ok _ (closed_walk hg loop)
    · simp [passes,loop]
  · exact fun ok g hg => ok g (pruned_subset base hg)

/-- Acceptance and rejection coincide for all graphs, including
empty graphs, arbitrary arities and distinct callback alternatives. -/
theorem optimize_eq (base : List Graph) :
    (optimize base).isSome = (saturate base).all passes :=
  (Frontier.verdict (cyclic base)).trans (prune_eq base)

/-- A successful optimized result retains exactly the self-graphs
of the original closure, including non-idempotent permutations. -/
theorem self_graphs {base gs : List Graph} (ok : optimize base = some gs)
    (g : Graph) (loop : g.src = g.dst) : g ∈ gs ↔ g ∈ saturate base := by
  rw [Frontier.result_mem (base := cyclic base) ok]
  exact ⟨fun hg => pruned_subset base hg, fun hg => closed_walk hg loop⟩

theorem size_le {α : Type} [DecidableEq α] {xs ys : List α}
    (once : xs.Nodup) (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp once
    let other := ys.filter (fun y => decide (y ≠ x))
    have less : other.length < ys.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨x,sub List.mem_cons_self,by simp⟩
    have keep : xs ⊆ other := by
      intro y hy
      refine List.mem_filter.mpr ⟨sub (.tail _ hy), decide_eq_true ?_⟩
      exact fun eq => absent (eq ▸ hy)
    exact Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (ih rest keep) less)

/-- The reference procedure considers every compatible ordered pair
again in its final fixed-point round. The optimized procedure uses at
most this many path extensions across *all* of its rounds, including
when it exits early. Diagonal tests are separate in both procedures. -/
theorem extension_bound (base : List Graph) :
    let full := saturate base
    (run base).extensions ≤
      (full.flatMap fun a => (full.filter (fun b => a.dst == b.src)).map (Prod.mk a)).length := by
  obtain ⟨pairs,once,count,valid⟩ := Frontier.accounting (cyclic base)
  unfold run
  rw [← count]
  apply size_le once
  rintro ⟨a,b⟩ hit
  obtain ⟨ha,hb,ends⟩ := valid _ hit
  exact List.mem_flatMap.mpr ⟨a,pruned_subset base ha,
    List.mem_map.mpr ⟨b,List.mem_filter.mpr
      ⟨mem_saturate (cyclic_subset base hb), beq_iff_eq.mpr ends⟩,rfl⟩⟩

#print axioms extension_bound
#print axioms optimize_eq
#print axioms self_graphs
end Risp.HandlerGroup.SizeChange
