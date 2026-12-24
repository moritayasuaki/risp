import HandlerSCTProbeSize
import HandlerSCTProbeRandom
import HandlerSCTBarrierGrowth

/-!
An input-access lower bound for returning an optimal variable order
of a shared ROBDD forest. The support, node set and root count can be
known for free. A reader can use arbitrary computation, memory and
advice common to the family. Each query reveals one complete root.
This counts probes in the explicit root-array model. It does not
exclude time polynomial in the input size times the number of subsets.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Probe

structure Reader (σ : Type) where
  start : σ
  action : σ → Sum (List Var) (Nat × (Option BDD → σ))

structure Log where
  order : List Var
  reads : List Nat

variable {σ : Type} {s : Reader σ} {ds es : List BDD} {st : σ} {a b : Log}
  {k i : Nat}

inductive Runs (s : Reader σ) (ds : List BDD) : σ → Log → Prop
  | done {state ys} (out : s.action state = .inl ys) : Runs s ds state ⟨ys,[]⟩
  | read {state : σ} {j : Nat} {next : Option BDD → σ} {log : Log}
      (query : s.action state = .inr (j,next))
      (more : Runs s ds (next (ds[j]?)) log) : Runs s ds state ⟨log.order,j :: log.reads⟩

theorem Runs.indistinguishable (r : Runs s ds st a) (q : Runs s es st b)
    (eq : ∀ j ∈ a.reads, ds[j]? = es[j]?) : a.order = b.order := by
  induction r generalizing b with
  | done out =>
    cases q with
    | done other => exact Sum.inl.inj (out.symm.trans other)
    | read query _ => rw [out] at query; contradiction
  | @read state j next log query more ih =>
    cases q with
    | done out => rw [out] at query; contradiction
    | read other rest =>
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Sum.inr.inj (query.symm.trans other))
      have h := eq j List.mem_cons_self
      rw [← h] at rest
      have tail := ih rest (fun l m => eq l (List.mem_cons_of_mem _ m))
      exact tail

theorem Runs.changed {v : Bool} (r : Runs s (base k) st a)
    (q : Runs s (change k i v) st b) (skip : i ∉ a.reads) : a.order = b.order := by
  apply r.indistinguishable q
  intro j h
  exact (List.getElem?_set_ne (show i ≠ j from fun e => skip (e ▸ h))).symm

/-- The solver only has to work for this one fixed node set and root count. -/
structure Instance (k : Nat) (ds : List BDD) : Prop where
  live : Live ds (variables k)
  length : ds.length = (base k).length
  graph : ∀ d, d ∈ nodes ds ↔ d ∈ nodes (base k)

theorem base_ok (k : Nat) : Instance k (base k) :=
  ⟨base_live k,rfl,fun _ => Iff.rfl⟩

theorem change_ok (hi : i < 4^k) (v : Bool) : Instance k (change k i v) :=
  ⟨change_live hi v,by simp [change],same_nodes hi v⟩

def Solves (s : Reader σ) (k : Nat) :=
  ∀ ds, Instance k ds → ∃ log, Runs s ds s.start log ∧ Optimal ds (variables k) log.order

theorem must_read (ok : Solves s k) (r : Runs s (base k) s.start a)
    (i : Nat) (hi : i < 4^k) : i ∈ a.reads := by
  apply Classical.byContradiction
  intro skip
  apply conflict hi a.order
  intro v
  obtain ⟨out,run,good⟩ := ok _ (change_ok hi v)
  rw [r.changed run skip]
  exact good

theorem lower (ok : Solves s k) (r : Runs s (base k) s.start a) :
    4^k ≤ a.reads.length := by
  have sub : List.range (4^k) ⊆ a.reads :=
    fun _ m => must_read ok r _ (List.mem_range.mp m)
  simpa only [List.length_range] using size_le List.nodup_range sub

theorem exact_reader (ok : Solves s k) :
    ∃ log, Runs s (base k) s.start log ∧ Optimal (base k) (variables k) log.order ∧
      4^k ≤ log.reads.length := by
  obtain ⟨log,r,good⟩ := ok _ (base_ok k)
  exact ⟨log,r,good,lower ok r⟩

noncomputable def wrong (k : Nat) (ds : List BDD) (log : Log) : Bool := by
  classical
  exact decide (¬ Optimal ds (variables k) log.order)

/-- A finite uniform seed list (possibly with repetitions), error at most
one third on each input. The sum form avoids rounding the expectation. -/
theorem randomized {α : Type} (k : Nat) (seeds : List α) (plan : α → Reader σ)
    (logs : α → List BDD → Log)
    (done : ∀ a ds, Instance k ds → Runs (plan a) ds (plan a).start (logs a ds))
    (low : ∀ ds, Instance k ds →
      3 * (seeds.countP fun a => wrong k ds (logs a ds)) ≤ seeds.length) :
    4^k * seeds.length ≤ 3 * (seeds.map fun a => (logs a (base k)).reads.length).sum := by
  refine expected_probes seeds (4^k) (fun a => (logs a (base k)).reads)
    (fun a i v => wrong k (change k i v) (logs a (change k i v)))
    (fun i hi v => low _ (change_ok hi v)) ?_
  intro a i hi
  by_cases seen : i ∈ (logs a (base k)).reads
  · exact .inl seen
  right
  apply Classical.byContradiction
  intro neither
  apply conflict hi (logs a (base k)).order
  intro v
  rw [Runs.changed (done a _ (base_ok k)) (done a _ (change_ok hi v)) seen]
  have correct : wrong k (change k i v) (logs a (change k i v)) ≠ true := by
    cases v
    · exact fun h => neither (.inl h)
    · exact fun h => neither (.inr h)
  simpa [wrong] using correct

/-- Even the expected bound beats every polynomial in the number
of tests times 2^n. Here the input itself is exponential in n. -/
theorem growth (c d : Nat) :
    ∃ k₀, ∀ k ≥ k₀, 3 * (c * (variables k).length^d * 2^(variables k).length) < 4^k := by
  obtain ⟨K,grow⟩ := Barrier.dominates (3*c*5^d*32) d
  refine ⟨K,?_⟩
  intro k hk
  rw [variables_length]
  calc
    _ ≤ 3 * (c * (5*(k+1))^d * 2^(k+5)) :=
      Nat.mul_le_mul_left 3 (Nat.mul_le_mul_right _
        (Nat.mul_le_mul_left c (Nat.pow_le_pow_left (by omega) d)))
    _ = (3*c*5^d*32*(k+1)^d)*2^k := by
      rw [Nat.mul_pow,Nat.pow_add,show 2^5 = 32 by decide]
      ac_rfl
    _ < 2^(k/2)*2^k := Nat.mul_lt_mul_of_pos_right (grow k hk) (Nat.pow_pos (by decide))
    _ ≤ 2^k*2^k := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    _ = 4^k := by rw [← Nat.mul_pow]

theorem exceeds (c d : Nat) :
    ∃ k₀, ∀ k ≥ k₀, ∀ {σ : Type} (s : Reader σ), Solves s k →
      ∃ log, Runs s (base k) s.start log ∧
        c * (variables k).length^d * 2^(variables k).length < log.reads.length := by
  obtain ⟨K,h⟩ := growth c d
  refine ⟨K,?_⟩
  intro k hk σ s ok
  obtain ⟨log,r,_,len⟩ := exact_reader ok
  have := h k hk
  exact ⟨log,r,by omega⟩

/-- One scan suffices when local computation is free. The cost of
Space.solve is deliberately outside this measure. -/
def scan (xs : List Var) (r : Nat) : Reader (List BDD) where
  start := []
  action seen :=
    if seen.length < r then
      .inr (seen.length,fun d => seen ++ [d.getD (.leaf false)])
    else .inl (Space.solve seen xs).order

private theorem scanning (xs : List Var) (seen rest : List BDD) :
    Runs (scan xs (seen ++ rest).length) (seen ++ rest) seen
      ⟨(Space.solve (seen ++ rest) xs).order,List.range' seen.length rest.length⟩ := by
  induction rest generalizing seen with
  | nil =>
    simp only [List.append_nil,List.length_nil,List.range']
    exact .done (by simp [scan])
  | cons d rest ih =>
    rw [List.length_cons,List.range']
    apply Runs.read (log := ⟨(Space.solve (seen ++ d :: rest) xs).order,
      List.range' (seen.length+1) rest.length⟩) (next := fun a => seen ++ [a.getD (.leaf false)])
    · simp [scan]
    · rw [List.getElem?_append_right (Nat.le_refl _),Nat.sub_self,List.getElem?_cons_zero]
      simpa [List.append_assoc] using ih (seen ++ [d])

theorem scan_upper {xs : List Var} (h : Live ds xs) (ordered : xs.Pairwise Before) :
    ∃ log, Runs (scan xs ds.length) ds [] log ∧ Optimal ds xs log.order ∧
      log.reads.length = ds.length := by
  obtain ⟨p,price,best⟩ := Space.optimal h ordered
  refine ⟨⟨_,List.range' 0 ds.length⟩,scanning xs [] ds,⟨p,?_⟩,List.length_range'⟩
  exact fun zs perm => price ▸ best zs perm

theorem scan_solves (k : Nat) :
    Solves (scan (variables k) (base k).length) k := by
  intro ds inst
  obtain ⟨log,r,good,_⟩ := scan_upper inst.live (sorted k)
  rw [inst.length] at r
  exact ⟨log,r,good⟩

/-- Explicit constants in the input-length lower bound. -/
theorem linear (ok : Solves s k) (r : Runs s (base k) s.start a) :
    (base k).length ≤ 2 * a.reads.length + 4 ∧
      3 * count (base k) ≤ 7 * a.reads.length + 17 := by
  have size := base_size k
  rw [Nat.pow_succ] at size
  rw [base_length]
  have work := lower ok r
  omega

theorem exceeds_randomized (c d : Nat) :
    ∃ k₀, ∀ k ≥ k₀, ∀ {α σ : Type} (seeds : List α) (_ : seeds ≠ [])
      (plan : α → Reader σ) (logs : α → List BDD → Log),
      (∀ a ds, Instance k ds → Runs (plan a) ds (plan a).start (logs a ds)) →
      (∀ ds, Instance k ds →
        3 * (seeds.countP fun a => wrong k ds (logs a ds)) ≤ seeds.length) →
      (c * (variables k).length^d * 2^(variables k).length) * seeds.length <
        (seeds.map fun a => (logs a (base k)).reads.length).sum := by
  obtain ⟨K,h⟩ := growth c d
  refine ⟨K,?_⟩
  intro k hk α σ seeds ne plan logs done low
  have gt := Nat.mul_lt_mul_of_pos_right (h k hk) (show 0 < seeds.length by cases seeds <;> simp_all)
  rw [Nat.mul_assoc 3] at gt
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_lt_of_le gt (randomized k seeds plan logs done low))

#print axioms scan_upper
#print axioms scan_solves
#print axioms linear
#print axioms exceeds_randomized
#print axioms Runs.indistinguishable
#print axioms must_read
#print axioms exact_reader
#print axioms randomized
#print axioms growth
#print axioms exceeds
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Probe
