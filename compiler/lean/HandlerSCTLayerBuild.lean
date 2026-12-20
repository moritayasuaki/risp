import HandlerSCTShannon

/-!
Reconstruct just the winning order, one frontier at a time. On descent
retain the residual roots in their original variable order. On return
translate each distinct root once, sharing both children by lookup in
the next layer. Only adjacent translation maps need to coexist.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Space

abbrev Layer := Std.HashMap BDD BDD

def lookup (m : Layer) (d : BDD) : BDD := m.getD d (.leaf false)

private def index (f : BDD → BDD) (ds : List BDD) (m : Layer) : Layer :=
  ds.foldl (fun acc d => acc.insert d (f d)) m

private theorem index_eq (f : BDD → BDD) (ds : List BDD) (m : Layer) (d : BDD) :
    lookup (index f ds m) d = if d ∈ ds then f d else lookup m d := by
  induction ds generalizing m with
  | nil => simp [index]
  | cons e ds ih =>
    change lookup (index f ds (m.insert e (f e))) d = _
    rw [ih]
    by_cases same : d = e
    · subst d
      simp [lookup]
    · simp [lookup,Std.HashMap.getD_insert,beq_iff_eq,same,Ne.symm same]

private theorem index_size (f : BDD → BDD) (ds : List BDD) (m : Layer) :
    (index f ds m).size ≤ m.size + ds.length := by
  induction ds generalizing m with
  | nil => simp [index]
  | cons e ds ih =>
    apply Nat.le_trans (ih (m.insert e (f e)))
    rw [Std.HashMap.size_insert,List.length_cons]
    split <;> omega

/-- The recursive call constructs one map for all of the remaining
roots. Neither the map nor a suspended call is retained in its values. -/
def assemble (i : Nat) : List Var → List BDD → Layer
  | [], ds => index (fun d => .leaf (eval d (fun _ => false))) ds ∅
  | v :: xs, ds =>
    let next := assemble (i+1) xs (problem.step ds v).2
    index (fun d =>
      let p := cofactors v d
      mk (i,none) (lookup next p.1) (lookup next p.2)) ds ∅

theorem assemble_size (i : Nat) (xs : List Var) (ds : List BDD) :
    (assemble i xs ds).size ≤ ds.length := by
  cases xs <;> rw [assemble] <;> apply Nat.le_trans (index_size _ ds ∅) <;> simp

/-- A skipped root is passed through unchanged. A charged root forks
into two children and can increase the frontier by at most one. -/
theorem step_width (ds : List BDD) (v : Var) :
    (problem.step ds v).2.length ≤ ds.length + (problem.step ds v).1 := by
  simp only [problem_step]
  have sub : advance ds v ⊆ ds.flatMap (fork v) := fun _ h => List.mem_eraseDups.mp h
  apply Nat.le_trans (size_le (unique_list _) sub)
  clear sub
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,List.filter_cons]
    cases h : active v d <;> simp [fork,h,-List.length_flatMap] <;> omega

private theorem step_budget (ds : List BDD) (v : Var) (xs : List Var) :
    (problem.step ds v).2.length + problem.cost (problem.step ds v).2 xs ≤
      ds.length + problem.cost ds (v :: xs) := by
  have := step_width ds v
  rw [Problem.cost]
  omega

/-- At any cut of the order, all remaining roots plus all remaining
level charges still fit in the initial width plus the original cost. -/
theorem layer_width (ds : List BDD) (left right : List Var) :
    let es := left.foldl (fun roots v => (problem.step roots v).2) ds
    es.length + problem.cost es right ≤ ds.length + problem.cost ds (left ++ right) := by
  induction left generalizing ds with
  | nil => exact Nat.le_refl _
  | cons v vs ih =>
    exact Nat.le_trans (ih (problem.step ds v).2) (step_budget ds v (vs ++ right))

/-- A charge for every entry of every map constructed by one assembly.
This is a proof metric only. The executable never collects the maps. -/
def layerEntries (i : Nat) : List Var → List BDD → Nat
  | [], ds => (assemble i [] ds).size
  | v :: xs, ds => (assemble i (v :: xs) ds).size +
      layerEntries (i+1) xs (problem.step ds v).2

theorem layer_entries_bound (i : Nat) (xs : List Var) (ds : List BDD) :
    layerEntries i xs ds ≤ (xs.length+1) * (ds.length + problem.cost ds xs) := by
  induction xs generalizing i ds with
  | nil => simpa [layerEntries,Problem.cost] using assemble_size i [] ds
  | cons v xs ih =>
    rw [layerEntries,List.length_cons,Nat.succ_mul,Nat.add_comm _ (ds.length + _)]
    exact Nat.add_le_add (Nat.le_trans (assemble_size i _ ds) (Nat.le_add_right _ _))
      (Nat.le_trans (ih _ _) (Nat.mul_le_mul_left _ (step_budget ds v xs)))

theorem assemble_eq {ds : List BDD} {xs : List Var} (h : Live ds xs) (i : Nat)
    {d : BDD} (mem : d ∈ ds) : lookup (assemble i xs ds) d = build i xs d := by
  induction xs generalizing ds i d with
  | nil => rw [assemble,index_eq,if_pos mem,build]
  | cons v xs ih =>
    have branch (b : Bool) : cofactor v b d ∈ advance ds v :=
      (mem_advance h.red).mpr ⟨d,mem,b,rfl⟩
    rw [assemble,index_eq,if_pos mem,problem_step,build]
    exact congr (congrArg (mk (i,none)) (ih h.step (i+1) (branch false)))
      (ih h.step (i+1) (branch true))

#print axioms assemble_size
#print axioms step_width
#print axioms layer_width
#print axioms layer_entries_bound
#print axioms assemble_eq
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Space
