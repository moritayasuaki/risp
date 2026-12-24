import HandlerSCTCutSpace
import HandlerSCTRecovery
import HandlerSCTFactorBound
import HandlerSCTCover
import HandlerSCTProjectOrder
import HandlerSCTFinish
import HandlerSCTBellman
import HandlerSCTAssignments
import HandlerSCTExtras
import HandlerSCTStructural

/-!
The fast attempts have a common contract. Every answer realizes a
minimum on the original roots. A failed attempt carries only counters.
The unrestricted search is selected only when no proof was obtained.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Adaptive

structure Stats where
  subsets : Nat := 0
  repairs : Nat := 0
  complete : Bool := false
  recovered : Bool := false
  cutVisits : Nat := 0
  coverVisits : Nat := 0
  projectWork : Nat := 0
  projectPeak : Nat := 0
  expanded : Nat := 0
  replay : Nat := 0
  assignments : Bool := false
  extras : Nat := 0
  rolling : Nat := 0
  layerPeak : Nat := 0
  deriving Repr

structure Report extends toIndependent : Independent.Result where
  stats : Stats
  deriving Repr

def capacity (n m : Nat) := n * (m + 1)

/-- Give each rolling layer the key storage of a full sparse table
with n tests in every key. A k-test key consumes only k slots. -/
def layerBudget (n m : Nat) := n * capacity n m

def connected (ds : List BDD) (xs : List Var) :=
  xs.all (Independent.partition ds xs).pick

structure Attempt where
  answer : Option Space.Result := none
  stats : Stats := {}
  deriving Repr

/-- The two-layer table is independent of the old sparse exceptions.
Its incumbent is an actual order found on the first incomplete rank. -/
def roll (ds : List BDD) (xs : List Var) (b : Cut.Report) (t : Refine.Report) : Bellman.State :=
  if t.answer.isSome then {}
  else Bellman.run ds xs b.cost (layerBudget xs.length (count ds))

def rescue (ds : List BDD) (xs : List Var) (b : Cut.Report) (t : Refine.Report)
    (r : Bellman.State) :=
  if t.answer.isSome then t.answer
  else if r.overflow && b.lower < 2 * xs.length then Assignments.solve ds xs
  else Bellman.answer ds xs b.toChoice r

/-- Keep the first incomplete layer available to the bounded search. -/
def prefixes (ds : List BDD) (xs : List Var) : Attempt :=
  let s := Sparse.run ds xs (capacity xs.length (count ds))
  let base : Stats := {subsets := s.visits, repairs := s.table.size}
  if s.overflow then
    match Recovery.solve ds xs with
    | some a => ⟨some a,{base with recovered := true}⟩
    | none =>
      let b := Cut.scan ds xs s
      let metrics := {base with cutVisits := b.visits}
      match Cut.solve b with
      | some a => ⟨some a,{metrics with recovered := true}⟩
      | none =>
        let t := Finish.scan ds xs s b
        let r := roll ds xs b t
        let out := rescue ds xs b t r
        ⟨out,{metrics with
          replay := b.visits
          expanded := t.visits
          recovered := out.isSome
          rolling := r.visits
          layerPeak := r.peak
          assignments := r.overflow && b.lower < 2 * xs.length}⟩
  else ⟨some (Sparse.answer ds xs s),{base with complete := true}⟩

/-- Check the graph structure before investing in an exponential
subset pass. Account for a failed projection even on later success. -/
def initial (ds : List BDD) (xs : List Var) : Attempt :=
  if xs.length < count ds ∧ connected ds xs = true then
    match shortcut ds xs with
    | some a => ⟨some a,{recovered := true}⟩
    | none =>
      let c := Cover.scan ds xs
      match c.answer with
      | some a => ⟨some a,{recovered := true, coverVisits := c.visits}⟩
      | none =>
        let p := ProjectOrder.scan ds xs
        let t := match p.answer with
          | some a => Attempt.mk (some a) {recovered := true}
          | none => prefixes ds xs
        ⟨t.answer,{t.stats with coverVisits := c.visits, projectWork := p.work, projectPeak := p.peak}⟩
  else {}

/-- The original order and every candidate cost at least n decisions.
Skip the missing-decision pass when even its sentinel is below n. -/
def attempt (ds : List BDD) (xs : List Var) : Attempt :=
  let t := initial ds xs
  if t.answer.isSome then t
  else if xs.length < count ds ∧ connected ds xs = true ∧
      xs.length ≤ (Matching.decisions ds).length + Extras.level xs.length xs.length + 1 then
    let e := Extras.solve ds xs
    ⟨e.1,{t.stats with extras := e.2, recovered := e.1.isSome, complete := false}⟩
  else t

def solve (ds : List BDD) (xs : List Var) : Report :=
  let t := attempt ds xs
  match t.answer with
  | some a => ⟨⟨a,xs.length⟩,t.stats⟩
  | none => ⟨Independent.solve ds xs,t.stats⟩

variable {ds : List BDD} {xs : List Var}

structure Counts (s : Stats) (n r m : Nat) : Prop where
  subsets : s.subsets ≤ 2^n
  repairs : s.repairs ≤ capacity n m
  cut : s.cutVisits ≤ 2^n
  cover : s.coverVisits ≤ 2^n
  projection : s.projectWork ≤ 4 * 2^n
  projectionPeak : s.projectPeak ≤ (n+2) * (3 * (r + r*m))
  expansions : s.expanded ≤ 2^n
  replay : s.replay ≤ 2^n
  extras : s.extras ≤ 2^n
  rolling : s.rolling ≤ 2^n
  layerPeak : s.layerPeak ≤ layerBudget n m

structure Sound (ds : List BDD) (xs : List Var) (t : Attempt) : Prop where
  counts : Counts t.stats xs.length ds.length (count ds)
  success : (t.stats.complete || t.stats.recovered) = t.answer.isSome
  exactResult : ∀ a, t.answer = some a →
    a.order.Perm xs ∧ a.cost = problem.cost ds a.order ∧
      (∀ ys, ys.Perm xs → a.cost ≤ problem.cost ds ys) ∧ a.work = 0 ∧ a.peak = 0

private theorem roll_bounds (h : Live ds xs) {b : Cut.Report} (ok : Cut.Valid ds xs b.toChoice)
    (t : Refine.Report) :
    let r := roll ds xs b t
    r.visits ≤ 2^xs.length ∧ r.peak ≤ layerBudget xs.length (count ds) := by
  simp only [roll]
  split
  · exact ⟨Nat.zero_le _,Nat.zero_le _⟩
  · exact ⟨Nat.le_of_succ_le (Bellman.visits_bound ..),
      (Bellman.storage h ok.cap _ (Nat.le_refl _)).2.1⟩

theorem prefixes_sound (h : Live ds xs) (sorted : xs.Pairwise Before) :
    Sound ds xs (prefixes ds xs) := by
  let limit := capacity xs.length (count ds)
  let s := Sparse.run ds xs limit
  have visits := Sparse.visits_bound ds xs limit
  have cut := Cut.visits_bound ds xs s
  have size := (Sparse.run_spec h limit).1.size
  simp only [prefixes]
  split
  · split
    · rename_i a success
      refine ⟨⟨visits,size,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,
        rfl,?_⟩
      intro t ok
      obtain rfl := Option.some.inj ok
      exact Recovery.optimal h sorted success
    · split
      · rename_i a success
        refine ⟨⟨visits,size,cut,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,rfl,?_⟩
        intro t ok
        obtain rfl := Option.some.inj ok
        exact Cut.optimal h sorted limit success
      · have valid := (Cut.scan_spec h sorted limit).1
        obtain ⟨v,p⟩ := roll_bounds h valid (Finish.scan ds xs s (Cut.scan ds xs s))
        refine ⟨⟨visits,size,cut,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,
          Finish.visits_bound ds xs s (Cut.scan ds xs s),cut,Nat.zero_le _,v,p⟩,rfl,?_⟩
        intro a ok
        simp only [rescue] at ok
        split at ok
        · exact Finish.optimal h limit valid ok
        · rename_i miss
          split at ok
          · exact Assignments.optimal h sorted ok
          · rw [roll,if_neg miss] at ok
            exact Bellman.optimal h valid ok
  · rename_i success
    refine ⟨⟨visits,size,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,
      rfl,?_⟩
    intro a ok
    obtain rfl := Option.some.inj ok
    obtain ⟨perm,cost,best⟩ := Sparse.optimal h sorted (Bool.eq_false_iff.mpr success)
    exact ⟨perm,cost,best,rfl,rfl⟩

theorem initial_sound (h : Live ds xs) (sorted : xs.Pairwise Before) :
    Sound ds xs (initial ds xs) := by
  have cover := Cover.visits_bound ds xs
  obtain ⟨work,peak⟩ := ProjectOrder.bounds h
  simp only [initial]
  split
  · split
    · rename_i a found
      refine ⟨by constructor <;> exact Nat.zero_le _,rfl,?_⟩
      intro t ok
      obtain rfl := Option.some.inj ok
      exact shortcut_optimal h sorted found
    · split
      · rename_i a found
        refine ⟨⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,cover,Nat.zero_le _,Nat.zero_le _,
          Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,rfl,?_⟩
        intro t ok
        obtain rfl := Option.some.inj ok
        exact Cover.optimal h sorted found
      · split
        · rename_i a found
          refine ⟨⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,cover,work,peak,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩,rfl,?_⟩
          intro t ok
          obtain rfl := Option.some.inj ok
          exact ProjectOrder.optimal h sorted found
        · obtain ⟨counts,ok,good⟩ := prefixes_sound h sorted
          exact ⟨⟨counts.subsets,counts.repairs,counts.cut,cover,work,peak,counts.expansions,counts.replay,
            counts.extras,counts.rolling,counts.layerPeak⟩,ok,good⟩
  · exact ⟨by constructor <;> exact Nat.zero_le _,rfl,by simp⟩

theorem attempt_sound (h : Live ds xs) (sorted : xs.Pairwise Before) :
    Sound ds xs (attempt ds xs) := by
  have prev := initial_sound h sorted
  simp only [attempt]
  split
  · exact prev
  split
  · have c := prev.counts
    exact ⟨⟨c.subsets,c.repairs,c.cut,c.cover,c.projection,c.projectionPeak,
      c.expansions,c.replay,Extras.visits_bound ds xs,c.rolling,c.layerPeak⟩,rfl,fun _ hit => Extras.optimal h sorted hit⟩
  · exact prev

theorem optimal (h : Live ds xs) (sorted : xs.Pairwise Before) :
    let a := solve ds xs
    a.order.Perm xs ∧ a.cost = problem.cost ds a.order ∧
      ∀ ys, ys.Perm xs → a.cost ≤ problem.cost ds ys := by
  simp only [solve]
  split
  · rename_i a found
    obtain ⟨p,eq,best,_⟩ := (attempt_sound h sorted).exactResult a found
    exact ⟨p,eq,best⟩
  · exact Independent.optimal h sorted

/-- A live eligible forest always finishes in the cover solver. An
ineligible forest makes zero cover visits, so the two subset budgets
can share one term in the combined bound. -/
theorem disjoint_passes (h : Live ds xs) :
    let s := (attempt ds xs).stats
    s.rolling = 0 ∨ s.coverVisits = 0 := by
  have before : (initial ds xs).stats.rolling = 0 ∨ (initial ds xs).stats.coverVisits = 0 := by
    simp only [initial]
    split
    · split
      · exact .inl rfl
      split
      · exact .inl rfl
      · rename_i miss
        have off : Cover.eligible ds ≠ true := by
          intro en
          have hit := Cover.complete h en
          rw [miss] at hit
          contradiction
        exact .inr (by simp [Cover.scan,off])
    · exact .inl rfl
  simp only [attempt]
  split
  · exact before
  split <;> exact before

structure Bounds (a : Report) (n r m : Nat) : Prop extends Counts a.stats n r m where
  disjoint : a.stats.rolling = 0 ∨ a.stats.coverVisits = 0
  balanced : Independent.Bounds a.toIndependent n (r+m)
  fast : (a.stats.complete || a.stats.recovered) = true → a.work = 0

theorem bounds (h : Live ds xs) (sorted : xs.Pairwise Before) :
    Bounds (solve ds xs) xs.length ds.length (count ds) := by
  obtain ⟨counts,ok,good⟩ := attempt_sound h sorted
  simp only [solve]
  split
  · rename_i a found
    obtain ⟨_,_,_,zero,peak⟩ := good a found
    refine ⟨counts,disjoint_passes h,⟨Nat.le_refl _,?_,?_,?_⟩,fun _ => zero⟩ <;> simp [zero,peak]
  · rename_i fail
    rw [fail] at ok
    exact ⟨counts,disjoint_passes h,Independent.bounds h,fun hit => by rw [hit] at ok; contradiction⟩

/-- Subset, projection and prefix counters. Mixed-assignment leaves
are charged separately by assignmentBudget. -/
def steps (s : Stats) :=
  s.subsets + s.cutVisits + s.coverVisits + s.projectWork + s.expanded + s.replay + s.extras + s.rolling

theorem Bounds.total {a : Report} {n r m : Nat} (b : Bounds a n r m) :
    steps a.stats ≤ 10 * 2^n := by
  have := b.subsets
  have := b.cut
  have := b.cover
  have := b.projection
  have := b.expansions
  have := b.replay
  have := b.extras
  have := b.rolling
  have := b.disjoint
  unfold steps
  omega

def assignmentBudget (s : Stats) (n : Nat) :=
  if s.assignments then n*(n-1) * 2^n else 0

theorem Bounds.combined {a : Report} {n r m : Nat} (b : Bounds a n r m) :
    steps a.stats + assignmentBudget a.stats n ≤ (10+n*(n-1)) * 2^n := by
  rw [Nat.add_mul]
  exact Nat.add_le_add b.total (by unfold assignmentBudget; split <;> omega)

theorem fast_of_hit (h : Live ds xs) (sorted : xs.Pairwise Before)
    (hit : (attempt ds xs).answer.isSome = true) :
    let a := solve ds xs
    a.work = 0 ∧ steps a.stats ≤ 10 * 2^xs.length := by
  obtain ⟨a,found⟩ := Option.isSome_iff_exists.mp hit
  have ok := (attempt_sound h sorted).success.trans hit
  exact ⟨(bounds h sorted).fast (by simp only [solve,found]; exact ok),(bounds h sorted).total⟩

/-- The variable count bounds the missing-decision budget. Even a
large input forest qualifies if some order fits the budget. -/
theorem extras_two (h : Live ds xs) (sorted : xs.Pairwise Before)
    (one : connected ds xs = true) (room : xs.length < count ds)
    {ys : List Var} (p : ys.Perm xs)
    (fits : problem.cost ds ys ≤ (Matching.decisions ds).length + Extras.level xs.length xs.length ∨
      count ds ≤ (Matching.decisions ds).length + Extras.level xs.length xs.length + 1) :
    let a := solve ds xs
    a.work = 0 ∧ steps a.stats ≤ 10 * 2^xs.length := by
  have le := (h.perm p).lower
  rw [p.length_eq] at le
  have enough : xs.length ≤ (Matching.decisions ds).length + Extras.level xs.length xs.length + 1 := by
    omega
  apply fast_of_hit h sorted
  simp only [attempt]
  split
  · assumption
  rw [if_pos ⟨room,one,enough⟩]
  exact Extras.complete h p fits

theorem shortcut_zero (h : Live ds xs) (sorted : xs.Pairwise Before)
    (one : connected ds xs = true) (room : xs.length < count ds)
    (hit : (shortcut ds xs).isSome = true) :
    let a := solve ds xs
    a.work = 0 ∧ steps a.stats = 0 := by
  obtain ⟨a,found⟩ := Option.isSome_iff_exists.mp hit
  have zero := (shortcut_optimal h sorted found).2.2.2.1
  simp [solve,attempt,initial,one,room,found,steps,zero]

/-- No unrestricted search is needed for connected inputs with at
most one decision beyond the distinct nonterminal roots. -/
theorem closed_zero (h : Live ds xs) (sorted : xs.Pairwise Before)
    (one : connected ds xs = true) (room : xs.length < count ds)
    (few : count ds ≤ (Matching.decisions ds).length + 1)
    (many : 2 ≤ (Matching.decisions ds).length) :
    let a := solve ds xs
    a.work = 0 ∧ steps a.stats = 0 := by
  obtain ⟨a,ok⟩ := Option.isSome_iff_exists.mp (Closed.complete h sorted few many)
  exact shortcut_zero h sorted one room (by simp [shortcut,ok])

theorem blocks_zero (h : Live ds xs) (sorted : xs.Pairwise Before)
    (one : connected ds xs = true) (room : xs.length < count ds)
    (hit : (Blocks.solve ds xs).isSome = true) :
    let a := solve ds xs
    a.work = 0 ∧ steps a.stats = 0 := by
  obtain ⟨a,ok⟩ := Option.isSome_iff_exists.mp hit
  apply shortcut_zero h sorted one room
  simp only [shortcut,ok]
  repeat' first | rfl | split

/-- An early certificate always supersedes the prefix solver. -/
private theorem selected (one : connected ds xs = true) (room : xs.length < count ds)
    (hit : (Cover.scan ds xs).answer.isSome = true ∨
      (ProjectOrder.scan ds xs).answer.isSome = true ∨
      (prefixes ds xs).answer.isSome = true) : (attempt ds xs).answer.isSome = true := by
  suffices ok : (initial ds xs).answer.isSome = true by simp [attempt,ok]
  simp only [initial,one,room,and_self,if_true]
  split
  · rfl
  split
  · rfl
  · rename_i cover
    split
    · rfl
    · rename_i project
      simp only [cover,project,Option.isSome_none,Bool.false_eq_true,false_or] at hit
      exact hit

/-- For every connected forest of positive pairwise conjunctions
requiring optimization, the unrestricted search is unnecessary. -/
theorem pairwise_two (h : Live ds xs) (sorted : xs.Pairwise Before)
    (one : connected ds xs = true) (room : xs.length < count ds)
    (en : Cover.eligible ds = true) :
    let a := solve ds xs
    a.work = 0 ∧ steps a.stats ≤ 10 * 2^xs.length :=
  fast_of_hit h sorted (selected one room (.inl (Cover.complete h en)))

theorem projected_two (h : Live ds xs) (sorted : xs.Pairwise Before)
    (one : connected ds xs = true) (room : xs.length < count ds)
    (hit : (ProjectOrder.scan ds xs).answer.isSome = true) :
    let a := solve ds xs
    a.work = 0 ∧ steps a.stats ≤ 10 * 2^xs.length :=
  fast_of_hit h sorted (selected one room (.inr (.inl hit)))

theorem connected_two (h : Live ds xs) (sorted : xs.Pairwise Before)
    (one : connected ds xs = true) (room : xs.length < count ds)
    (fits : Sparse.Fits ds xs (capacity xs.length (count ds))) :
    let a := solve ds xs
    a.work = 0 ∧ steps a.stats ≤ 10 * 2^xs.length := by
  have ok := (Sparse.run_spec h _).1.fits fits
  exact fast_of_hit h sorted (selected one room (.inr (.inr (by simp [prefixes,ok]))))

theorem recovered_two (h : Live ds xs) (sorted : xs.Pairwise Before)
    (one : connected ds xs = true) (room : xs.length < count ds)
    (over : (Sparse.run ds xs (capacity xs.length (count ds))).overflow = true)
    {a : Space.Result} (found : Recovery.solve ds xs = some a) :
    let b := solve ds xs
    b.work = 0 ∧ steps b.stats ≤ 10 * 2^xs.length :=
  fast_of_hit h sorted (selected one room (.inr (.inr (by simp [prefixes,over,found]))))

theorem cut_two (h : Live ds xs) (sorted : xs.Pairwise Before)
    (one : connected ds xs = true) (room : xs.length < count ds)
    (over : (Sparse.run ds xs (capacity xs.length (count ds))).overflow = true)
    (miss : Recovery.solve ds xs = none) {a : Space.Result}
    (found : Cut.solve (Cut.scan ds xs
      (Sparse.run ds xs (capacity xs.length (count ds)))) = some a) :
    let b := solve ds xs
    b.work = 0 ∧ steps b.stats ≤ 10 * 2^xs.length :=
  fast_of_hit h sorted (selected one room (.inr (.inr (by simp [prefixes,over,miss,found]))))

theorem late_two (h : Live ds xs) (sorted : xs.Pairwise Before)
    (one : connected ds xs = true) (room : xs.length < count ds)
    (over : (Sparse.run ds xs (capacity xs.length (count ds))).overflow = true)
    (late : xs.length ≤ (Sparse.run ds xs (capacity xs.length (count ds))).blocked + 1) :
    let b := solve ds xs
    b.work = 0 ∧ steps b.stats ≤ 10 * 2^xs.length := by
  cases quick : Recovery.solve ds xs with
  | some a => exact recovered_two h sorted one room over quick
  | none =>
    obtain ⟨a,found⟩ := Option.isSome_iff_exists.mp (Cut.late ds xs _ late)
    exact cut_two h sorted one room over quick found

theorem refinement_two (h : Live ds xs) (sorted : xs.Pairwise Before)
    (one : connected ds xs = true) (room : xs.length < count ds)
    (over : (Sparse.run ds xs (capacity xs.length (count ds))).overflow = true)
    (miss : Recovery.solve ds xs = none)
    (more : Cut.solve (Cut.scan ds xs (Sparse.run ds xs (capacity xs.length (count ds)))) = none)
    (hit : let s := Sparse.run ds xs (capacity xs.length (count ds))
           (Finish.scan ds xs s (Cut.scan ds xs s)).answer.isSome = true) :
    let b := solve ds xs
    b.work = 0 ∧ steps b.stats ≤ 10 * 2^xs.length := by
  apply fast_of_hit h sorted (selected one room (.inr (.inr ?_)))
  dsimp only at hit
  simp only [prefixes,over,if_true,miss,more,rescue,hit]

/-- The two tables need only accommodate competitive improvements at
each rank. An earlier success does not require any fit hypothesis. -/
theorem rolling_two (h : Live ds xs) (sorted : xs.Pairwise Before)
    (one : connected ds xs = true) (room : xs.length < count ds)
    (fit : let limit := capacity xs.length (count ds)
           let b := Cut.scan ds xs (Sparse.run ds xs limit)
           Bellman.Fits ds xs b.cost (xs.length * limit)) :
    let a := solve ds xs
    a.work = 0 ∧ steps a.stats ≤ 10 * 2^xs.length := by
  apply fast_of_hit h sorted (selected one room (.inr (.inr ?_)))
  let limit := capacity xs.length (count ds)
  have valid := (Cut.scan_spec h sorted limit).1
  have ok := (Bellman.layers_spec h valid.cap (xs.length * limit) (Nat.le_refl _)).1.fits fit
  simp only [prefixes]
  split
  · split
    · rfl
    split
    · rfl
    simp only [rescue,roll]
    split
    · assumption
    · rw [if_neg (fun e => by
        have bad := (Bool.and_eq_true_iff.mp e).1
        exact Bool.noConfusion (ok.symm.trans bad))]
      exact Bellman.complete h valid fit
  · rfl

theorem middle_two (h : Live ds xs) (sorted : xs.Pairwise Before)
    (one : connected ds xs = true) (room : xs.length < count ds)
    (bound : Space.choices (xs.length-1) ((xs.length-1)/2) ≤ capacity xs.length (count ds)) :
    let a := solve ds xs
    a.work = 0 ∧ steps a.stats ≤ 10 * 2^xs.length :=
  rolling_two h sorted one room (Bellman.fits_middle (Nat.mul_le_mul_left _ bound))

/-- Input families for which every order of a given prefix has the
same cost require zero exceptions, regardless of support overlap. -/
theorem invariant_fits
    (same : ∀ ys, ys.Sublist xs → ∀ zs, zs.Perm ys → problem.cost ds zs = problem.cost ds ys)
    (limit : Nat) : Sparse.Fits ds xs limit := by
  refine ⟨[],Nat.zero_le _,?_⟩
  intro ys sub req
  obtain ⟨zs,p,lt⟩ := req.improves
  rw [same ys sub zs p] at lt
  exact (Nat.lt_irrefl _ lt).elim

/-- A diagram with enough existing decisions can afford every key.
There is no additional assumption on dependencies or on the prices. -/
theorem dense_fits (h : 2^xs.length ≤ capacity xs.length (count ds)) :
    Sparse.Fits ds xs (capacity xs.length (count ds)) := by
  obtain ⟨keys,size,all⟩ := DP.sublist_cover xs
  exact ⟨keys,size ▸ h,fun ys sub _ => all ys sub⟩

#print axioms extras_two
#print axioms closed_zero
#print axioms blocks_zero
#print axioms shortcut_zero
#print axioms pairwise_two
#print axioms projected_two
#print axioms prefixes_sound
#print axioms attempt_sound
#print axioms fast_of_hit
#print axioms refinement_two
#print axioms rolling_two
#print axioms middle_two
#print axioms dense_fits
#print axioms optimal
#print axioms bounds
#print axioms recovered_two
#print axioms disjoint_passes
#print axioms Bounds.total
#print axioms Bounds.combined
#print axioms cut_two
#print axioms late_two
#print axioms connected_two
#print axioms invariant_fits
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Adaptive
