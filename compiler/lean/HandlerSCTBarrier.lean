import HandlerSCTBarrierBase
import HandlerSCTBarrierBlocks
import HandlerSCTBarrierSplit
import HandlerSCTBarrierTable

/-!
A lower bound on the work of Exact.search itself. The witnesses are
shared reduced tables with four nonterminal roots on n+1 tests and
2(n+1) decision nodes. No assumption about a failed search is needed.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Barrier

/-- A subproblem that pays twice at its first test cannot attain the
length bound. The depth of left recursion can grow with the input. -/
private theorem work {es : List BDD} {x z : Var} {xs : List Var}
    (h : Live es ((x::xs) ++ [z])) (s : (x::xs).Pairwise Before)
    (p : es.Perm (.leaf false :: (roots x (x::xs) ++ [atom z])))
    (large : 8 ≤ (x::xs).length) :
    let n := (x::xs).length
    let w := (Adaptive.solve es ((x::xs) ++ [z])).work
    2^(n+n/2) ≤ ((n+1)*(n/2+1))*w ∧
      ∀ k, n = 2^k → 4^n ≤ 2^((k+2)^2)*w := by
  have many : 1 ≤ xs.length := by simp at large; omega
  have main := live s many
  have spans : ∃ a ∈ roots x (x::xs), ∀ v ∈ x::xs, Depends a v :=
    ⟨chain true _,List.mem_cons_self,fun v hv => (chain_dep true s v).mpr hv⟩
  have touch : ∀ a ∈ roots x (x::xs), ∃ v ∈ x::xs, Depends a v := by
    intro a ha
    refine ⟨x,List.mem_cons_self,?_⟩
    simp only [roots,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · exact (chain_dep true s x).mpr List.mem_cons_self
    · exact (chain_dep false s x).mpr List.mem_cons_self
    · exact (atom_dep x x).mpr rfl
  obtain ⟨ds,perm,forced⟩ := isolated h p (by simp)
    (fun a ha v dep => (main.support v).mpr ⟨a,ha,dep⟩) spans touch (atom_dep z)
  have lower := forced (no_shortcut s large perm)
  have liveDS := perm_live main perm
  have fee (v) (hv : v ∈ x::xs) : 2 ≤ (ds.filter (active v)).length := by
    rw [(perm.filter _).length_eq]
    exact wide s v hv
  have room : (x::xs).length < count ds := by
    rw [count_congr (fun _ => perm.mem_iff),nodes s many]
    omega
  have high := Space.solve_wide liveDS fee (by omega) room
  exact ⟨Nat.le_trans (Space.solve_work_lower (by omega) high) (Nat.mul_le_mul_left _ lower),
    fun _ e => Nat.le_trans (Space.solve_deep liveDS fee e room) (Nat.mul_le_mul_left _ lower)⟩

private def rest (n : Nat) : List Var :=
  (List.range (n-1)).map fun i => (i+1,none)

private theorem size {n : Nat} (large : 8 ≤ n) : ((0,none)::rest n).length = n := by
  simp [rest]
  omega

private theorem sorted {n : Nat} (large : 8 ≤ n) :
    (((0,none)::rest n) ++ [(n,none)]).Pairwise Before := by
  have mid : (rest n).Pairwise Before := by
    rw [rest,List.pairwise_map]
    exact List.pairwise_lt_range.imp (fun lt => Or.inl (Nat.succ_lt_succ lt))
  refine List.pairwise_append.mpr ⟨List.pairwise_cons.mpr ⟨?_,mid⟩,by simp,?_⟩
  · intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact .inl (Nat.succ_pos _)
  · intro v hv w hw
    obtain rfl := List.mem_singleton.mp hw
    rcases List.mem_cons.mp hv with rfl|mem
    · exact .inl (show 0 < n by omega)
    · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
      have := List.mem_range.mp hi
      exact .inl (show i+1 < n by omega)

/-- Variables 0 through n−1 form the large component. Variable n is
used only by the fourth root. -/
def family (n : Nat) := table (0,none) (n,none) ((0,none)::rest n)

/-- The measured counter is the production optimizer's balanced work,
including its actual dispatch, partition, certificates and pruning.
The number of variables, decision nodes and roots is verified here. -/
structure Profile (n : Nat) (t : Table) : Prop where
  reduced : ∀ key, Reduced (t.root key)
  tests : (variables t).length = n+1
  decisions : t.nodeCount = 2*(n+1)
  rootsWithDefault : (Exact.roots t).length = 5
  upper : (search t).work ≤ 4^(n+1)
  lower : 2^(n+n/2) ≤ ((n+1)*(n/2+1)) * (search t).work
  deep : ∀ k, n = 2^k → 4^n ≤ 2^((k+2)^2) * (search t).work

private theorem of_roots {t : Table} {n : Nat} {x z : Var} {xs : List Var}
    (s : ((x::xs) ++ [z]).Pairwise Before) (len : (x::xs).length = n) (large : 8 ≤ n)
    (h : Live (Exact.roots t) ((x::xs) ++ [z]))
    (p : (Exact.roots t).Perm (.leaf false :: (roots x (x::xs) ++ [atom z])))
    (m : t.nodeCount = 2*(x::xs).length + 2) : Profile n t := by
  have supportEq := WitnessTree.support_eq h s
  have tests : (variables t).length = n+1 := by
    rw [variables,supportEq,List.length_append,len]
    rfl
  have reduced : ∀ key, Reduced (t.root key) := fun key =>
    h.red _ (Exact.root_mem _ key)
  have upper := (search_bound reduced).balanced.four
  rw [tests] at upper
  have le := work h (List.pairwise_append.mp s).1 p (by omega)
  dsimp only at le
  rw [len,← supportEq] at le
  refine ⟨reduced,tests,?_,p.length_eq,upper,le.1,le.2⟩
  omega

theorem profile (n : Nat) (large : 8 ≤ n) : Profile n (family n) := by
  have s := sorted large
  have len := size large
  have many : 1 ≤ (rest n).length := by simp only [List.length_cons] at len; omega
  exact of_roots s len large (table_live s many) (table_perm s many) (table_nodes s many)

/-- For every fixed polynomial allowance, all sufficiently large
members exceed that allowance times the number of subsets. -/
theorem exceeds_two (c d : Nat) :
    ∃ n₀, ∀ n ≥ n₀,
      c*(n+1)^d * 2^(n+1) < (search (family n)).work := by
  obtain ⟨threshold,above⟩ := gap c d
  exact ⟨max 8 threshold,fun n big =>
    above n (Nat.le_trans (Nat.le_max_right ..) big) _
      (profile n (Nat.le_trans (Nat.le_max_left ..) big)).lower⟩

/-- No fixed rational base a/b below four gives a uniform bound,
even with arbitrary constant c and polynomial degree d. Multiplying
through by b^(n+1) keeps the statement entirely in natural numbers. -/
theorem exceeds_smaller_base (a b c d : Nat) (positive : 0 < b) (smaller : a < 4*b) :
    ∃ k₀, ∀ k ≥ k₀, let n := 2^k
      c*(n+1)^d * a^(n+1) < b^(n+1) * (search (family n)).work := by
  obtain ⟨threshold,above⟩ := gap_four a b c d positive smaller
  refine ⟨max 3 threshold,fun k big => ?_⟩
  have le : 3 ≤ k := Nat.le_trans (Nat.le_max_left ..) big
  have large : 8 ≤ 2^k := Nat.pow_le_pow_right (by decide : 0 < 2) le
  exact above k (Nat.le_trans (Nat.le_max_right ..) big) _ ((profile _ large).deep k rfl)

#print axioms profile
#print axioms exceeds_two
#print axioms exceeds_smaller_base
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Barrier
