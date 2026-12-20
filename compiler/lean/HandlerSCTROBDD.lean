import HandlerSCTRelation
import HandlerSCTGenerators

/-!
The executable checker keeps just the canonical roots on success.
The unique and computed tables used during construction can be released.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD

private def release (s : Table) : Table := { s with manager := empty }

def optimize (base : List Graph) : Option Table :=
  let edges := generators base
  if edges.all Frontier.check then (engine.solve edges).map release else none

theorem optimize_eq (base : List Graph) :
    (optimize base).isSome = (saturate base).all passes := by
  simp only [optimize]
  split
  · rw [Option.isSome_map,Engine.solve_eq,generators_eq]
  · rename_i fail
    exact Eq.symm (Bool.eq_false_iff.mpr fun pass =>
      fail (List.all_eq_true.mpr fun g hg =>
        (Frontier.check_eq g).trans (List.all_eq_true.mp pass g
          (generators_subset base (mem_saturate hg)))))

variable {base : List Graph} {s : Table}

theorem result (found : optimize base = some s) :
    Valid s ∧ ∀ g, Member s g ↔ g ∈ saturate (generators base) := by
  simp only [optimize, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at found
  obtain ⟨_,t,h,rfl⟩ := found
  obtain ⟨ht,mem⟩ := engine.result h
  have ok : Valid t := ht
  exact ⟨⟨empty_good,ok.reduced,ok.query⟩,mem⟩

theorem covers_loops (found : optimize base = some s) {g : Graph}
    (hg : g ∈ saturate base) (loop : g.src = g.dst) :
    ∃ a, Member s a ∧ Sub a g := by
  obtain ⟨a,ha,le⟩ := generators_cover base _ (closed_walk hg loop)
  exact ⟨a,((result found).2 a).mpr ha,le⟩

/-- Count distinct reachable nonterminal nodes, excluding temporary
Apply results. Shared suffixes are traversed once across all roots. -/
def collect (seen : Std.HashSet BDD) (d : BDD) : Std.HashSet BDD :=
  match d with
  | .leaf _ => seen
  | .node _ l r _ => if seen.contains d then seen else collect (collect (seen.insert d) l) r

def Table.nodeCount (s : Table) :=
  (s.data.fold (fun seen _ v => collect seen v) ∅).size

#print axioms optimize_eq
#print axioms result
#print axioms covers_loops
end Risp.HandlerGroup.SizeChange.ROBDD
