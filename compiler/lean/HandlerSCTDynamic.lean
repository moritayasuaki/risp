import HandlerSCTSift

/-!
Dynamic block reordering in the size-change search. The scheduler
observes the growing DAG after each generator, so even a single sweep
can change order. The search counts new logical paths, never moves.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Dynamic

structure State where
  forest : Forest
  nextCheck : Nat
  checks : Nat := 0
  improvements : Nat := 0

def State.Member (s : State) := s.forest.Member
instance (s : State) (g : Graph) : Decidable (s.Member g) :=
  inferInstanceAs (Decidable (s.forest.Member g))

def State.nodeCount (s : State) := s.forest.cost

private def initial (cfg : Plan) : State :=
  ⟨⟨.natural,start⟩,cfg.width+1,0,0⟩

/-- Try the long-range proposal early, before a run of separated
choices can multiply. Once the graph has grown further, use local
sifting on the live DAG. The thresholds only affect optimization. -/
private def candidates (cfg : Plan) (s : State) (count : Nat) :=
  if cfg.hint ≠ .natural ∧ s.forest.order = .natural ∧ s.checks < 3 then [cfg.hint]
  else if count > 4 * cfg.width then nearby cfg.width s.forest
  else []

private def tune (cfg : Plan) (s : State) : State :=
  let count := s.nodeCount
  if count < s.nextCheck then s else
  let best := s.forest.sift (candidates cfg s count)
  let size := best.cost
  ⟨best,size + max 1 (size / 2),s.checks + 1,
    if size < count then s.improvements + 1 else s.improvements⟩

private theorem tune_spec (cfg : Plan) (s : State) (h : s.forest.Valid) :
    (tune cfg s).forest.Valid ∧ (tune cfg s).nodeCount ≤ s.nodeCount ∧
    ∀ g, (tune cfg s).Member g ↔ s.Member g := by
  simp only [tune]
  split
  · exact ⟨h,Nat.le_refl _,fun _ => .rfl⟩
  obtain ⟨good,better,mem⟩ := s.forest.sift_spec (candidates cfg s s.nodeCount) h
  refine ⟨good,?_,mem⟩
  exact better.elim (fun eq => Nat.le_of_eq (congrArg Forest.cost eq)) Nat.le_of_lt

def advance (cfg : Plan) (a : Graph) (s : State) : State :=
  let next := extend s.forest.order a s.forest.table
  tune cfg { s with forest.table := next }

theorem advance_spec (cfg : Plan) (a : Graph) (s : State) (h : s.forest.Valid) :
    (advance cfg a s).forest.Valid ∧
    (advance cfg a s).nodeCount ≤ (extend s.forest.order a s.forest.table).nodeCount ∧
    ∀ g, (advance cfg a s).Member g ↔
      s.Member g ∨ g = a ∨ ∃ b, s.Member b ∧ a.dst = b.src ∧ compose a b = g := by
  have hit := extend_spec a h
  obtain ⟨ok,smaller,same⟩ := tune_spec cfg
    {s with forest.table := extend s.forest.order a s.forest.table} hit.valid
  exact ⟨ok,smaller,fun g => (same g).trans (hit.mem g)⟩

def machine (cfg : Plan) : Engine State where
  ok s := s.forest.Valid
  mem := State.Member
  empty := initial cfg
  extend := advance cfg
  same s t := sameAcross s.forest.order s.forest.table t.forest.order t.forest.table
  safe s := allSafe s.forest.order s.forest.table
  init := (start_ok Layout.natural).valid
  absent g := ((start_ok Layout.natural).mem g).mp
  step a s hs := (advance_spec cfg a s hs).1
  step_iff a s hs := (advance_spec cfg a s hs).2.2
  same_iff _ _ := sameAcross_iff
  safe_iff _ := allSafe_iff

private def release (s : State) : State := { s with forest.table.manager := empty }

/-- The static and dynamic solvers differ only in their representation
of the generator closure. Original edges are checked before reordering. -/
def optimize (base : List Graph) : Option State :=
  let edges := generators base
  if edges.all Frontier.check then ((machine (plan edges)).solve edges).map release else none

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

variable {base : List Graph} {s : State}

theorem result (found : optimize base = some s) :
    s.forest.Valid ∧ ∀ g, s.Member g ↔ g ∈ saturate (generators base) := by
  simp only [optimize, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at found
  obtain ⟨_,t,h,rfl⟩ := found
  obtain ⟨ht,mem⟩ := (machine _).result h
  have ok : t.forest.Valid := ht
  exact ⟨⟨empty_good,ok.reduced,ok.query⟩,mem⟩

/-- A different order cannot change either verdict or any path query. -/
theorem fixed_eq (base : List Graph) :
    (optimize base).isSome = (ROBDD.optimize base).isSome := by
  rw [optimize_eq,ROBDD.optimize_eq]

theorem fixed_mem {t : Table} (found : optimize base = some s)
    (fixed : ROBDD.optimize base = some t) (g : Graph) :
    s.Member g ↔ Member t g :=
  ((result found).2 g).trans ((ROBDD.result fixed).2 g).symm

#print axioms advance_spec
#print axioms optimize_eq
#print axioms result
#print axioms fixed_mem
end Risp.HandlerGroup.SizeChange.ROBDD.Dynamic
