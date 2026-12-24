import HandlerSCTLevels
import HandlerSCTInherit

/-!
Exact prefix DP with a sparse table. A missing key at a completed level
inherits the order for all but the last test and appends that test. The
only necessary entries are keys on which no optimum can end that way.
On overflow the earlier levels are complete. They suffice to compute
each optimum at the first incomplete level without storing it.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Sparse

structure State where
  table : Table := {}
  visits : Nat := 0
  overflow : Bool := false
  /-- Cardinality of the first subset that could not be stored. -/
  blocked : Nat := 0

def visit (ds : List BDD) (limit : Nat) (ys : List Var) (s : State) : State :=
  let a := {s with visits := s.visits+1}
  if s.overflow then s else
    let best := pick ds s.table ys ys
    if price ds best < price ds (lookup s.table ys) then
      if s.table.size < limit ∨ ys ∈ s.table then
        {a with table := s.table.insert ys best}
      else {a with overflow := true, blocked := ys.length}
    else a

def run (ds : List BDD) (xs : List Var) (limit : Nat) :=
  levelsUntil xs (visit ds limit) {} State.overflow

/-- Once a new entry cannot fit, no later visit can affect the result.
The iterator stops without enumerating the rest of the power set. -/
theorem run_eq_levels (ds : List BDD) (xs : List Var) (limit : Nat) :
    run ds xs limit = levels xs (visit ds limit) {} := by
  apply levelsUntil_eq
  intro ys s stop
  simp [visit,stop]

/-- Use the original order on ties. No balanced calls are charged to
this path. Its subset visits and storage are tracked separately. -/
def answer (ds : List BDD) (xs : List Var) (s : State) : Space.Result :=
  let ys := lookup s.table xs
  let c := price ds ys
  ⟨if c < count ds then ys else xs,c,0,0⟩

/-- The input condition makes no reference to the algorithm or its output. -/
def Improves (ds : List BDD) (xs : List Var) : Prop :=
  ∃ ys, ys.Perm xs ∧ min (count ds) (problem.cost ds ys) <
    min (count ds) (problem.cost ds xs)

/-- An insertion is necessary only if every optimum changes the last
test. This criterion is independent of the table and its history. -/
def Required (ds : List BDD) (key : List Var) : Prop :=
  ∃ xs v, key = xs ++ [v] ∧ ∀ zs, zs.Perm xs → ¬Best ds key (zs ++ [v])

theorem Required.nonempty {ds key} (req : Required ds key) : key ≠ [] := by
  obtain ⟨_,_,rfl,_⟩ := req
  simp

theorem Required.improves {ds key} (req : Required ds key) : Improves ds key := by
  obtain ⟨xs,v,rfl,never⟩ := req
  apply Classical.byContradiction
  intro no
  refine never xs .rfl ⟨.rfl,fun ys p => Nat.le_of_not_gt fun lt => ?_⟩
  exact no ⟨ys,p,by simpa only [price,capped_eq] using lt⟩

def Fits (ds : List BDD) (vars : List Var) (limit : Nat) : Prop :=
  ∃ keys : List (List Var), keys.length ≤ limit ∧
    ∀ ys, ys.Sublist vars → Required ds ys → ys ∈ keys

structure Safe (ds : List BDD) (vars : List Var) (limit : Nat) (s : State) : Prop where
  size : s.table.size ≤ limit
  stored : ∀ ys ∈ s.table, ys.Sublist vars ∧ Required ds ys ∧ Best ds ys (lookup s.table ys)
  fits : Fits ds vars limit → s.overflow = false

variable {ds : List BDD} {vars xs ys : List Var} {s : State} {limit k : Nat}

def Done (ds : List BDD) (ys : List Var) (s : State) : Prop :=
  s.overflow = false → Best ds ys (lookup s.table ys)

/-- After overflow only the smaller levels have complete lookups. -/
def Covered (ds : List BDD) (ys : List Var) (s : State) : Prop :=
  s.overflow = false ∨ ys.length < s.blocked → Best ds ys (lookup s.table ys)

def Stage (ds : List BDD) (vars : List Var) (limit k : Nat) (s : State) : Prop :=
  Safe ds vars limit s ∧ s.blocked ≤ k ∧
    ∀ ys, ys.Sublist vars → ys.length < k → Covered ds ys s

private theorem room (safe : Safe ds vars limit s) (sub : ys.Sublist vars)
    (better : Required ds ys) (fit : Fits ds vars limit) :
    s.table.size < limit ∨ ys ∈ s.table := by
  by_cases mem : ys ∈ s.table
  · exact .inr mem
  obtain ⟨keys,le,covered⟩ := fit
  have nd := List.nodup_cons.mpr ⟨mt Std.HashMap.mem_keys.mp mem,s.table.nodup_keys⟩
  have incl : ys :: s.table.keys ⊆ keys := by
    rw [List.cons_subset]
    refine ⟨covered _ sub better,?_⟩
    intro zs hz
    obtain ⟨sub',better',_⟩ := safe.stored zs (Std.HashMap.mem_keys.mp hz)
    exact covered _ sub' better'
  have bound := size_le nd incl
  rw [List.length_cons,Std.HashMap.length_keys] at bound
  exact .inl (by omega)

theorem Safe.lookup_perm (safe : Safe ds vars limit s) (ys : List Var) :
    (lookup s.table ys).Perm ys :=
  Sparse.lookup_perm (fun zs hz => (safe.stored zs hz).2.2.1) ys

private theorem required_of_win (h : Live ds vars) (sub : ys.Sublist vars)
    (stage : Stage ds vars limit ys.length s) (ok : s.overflow = false)
    (best : Best ds ys xs)
    (win : price ds xs < price ds (lookup s.table ys)) : Required ds ys := by
  have miss : ys ∉ s.table := fun mem =>
    Nat.not_lt_of_ge ((stage.1.stored ys mem).2.2.2 xs best.1) win
  cases eq : ys.reverse with
  | nil =>
    have : ys = [] := List.reverse_eq_nil_iff.mp eq
    subst ys
    have := List.perm_nil.mp best.1
    subst xs
    exact (Nat.lt_irrefl _ win).elim
  | cons v vs =>
    have eq' : ys = vs.reverse ++ [v] := by simpa using congrArg List.reverse eq
    subst ys
    have prev := (List.sublist_append_left vs.reverse [v]).trans sub
    have opt := stage.2.2 _ prev (by simp) (.inl ok)
    rw [lookup_miss s.table vs.reverse v miss] at win
    refine ⟨vs.reverse,v,rfl,?_⟩
    intro zs perm good
    exact Nat.not_lt_of_ge (Nat.le_trans (extend h prev opt perm v)
      (good.2 _ best.1)) win

private theorem advance (h : Live ds vars) (sub : ys.Sublist vars) (len : ys.length = k)
    (stage : Stage ds vars limit k s) :
    let a := visit ds limit ys s
    Safe ds vars limit a ∧ a.blocked ≤ k ∧ Covered ds ys a ∧
      ∀ zs, Covered ds zs s → Covered ds zs a := by
  have required := required_of_win h sub (xs := pick ds s.table ys ys) (s := s)
    (limit := limit) (len.symm ▸ stage)
  obtain ⟨safe,blocked,prior⟩ := stage
  dsimp only [visit]
  split
  · rename_i overflow
    refine ⟨safe,blocked,?_,fun _ done => done⟩
    simp [Covered,overflow,len,Nat.not_lt_of_ge blocked]
  rename_i live
  have ok := Bool.eq_false_iff.mpr live
  have best := recurrence (t := s.table) h sub (by
    intro v mem
    apply prior _ (List.erase_sublist.trans sub) _ (.inl ok)
    rw [List.length_erase_of_mem mem]
    have := List.length_pos_of_mem mem
    omega)
  split
  · rename_i win
    have better := required ok best win
    have hitBest : Best ds ys (lookup (s.table.insert ys (pick ds s.table ys ys)) ys) := by
      rw [lookup_hit better.nonempty Std.HashMap.getElem?_insert_self]
      exact best
    have keep := fun zs => lookup_insert_best (zs := zs) h sub best (safe.lookup_perm ys)
    split
    · rename_i space
      refine ⟨⟨?_,?_,safe.fits⟩,blocked,?_,?_⟩
      · simp only [Std.HashMap.size_insert]
        split
        · exact safe.size
        · exact space.resolve_right (by assumption)
      · intro zs hit
        by_cases eq : ys = zs
        · subst zs
          exact ⟨sub,better,hitBest⟩
        · have old := safe.stored zs ((Std.HashMap.mem_insert.mp hit).resolve_left
            (fun b => eq (beq_iff_eq.mp b)))
          exact ⟨old.1,old.2.1,keep zs old.2.2⟩
      · exact fun _ => hitBest
      · exact fun zs done success => keep zs (done success)
    · rename_i full
      exact ⟨⟨safe.size,safe.stored,fun fit => (full (room safe sub better fit)).elim⟩,
        Nat.le_of_eq len,by simp [Covered],fun _ done _ => done (.inl ok)⟩
  · rename_i no
    refine ⟨⟨safe.size,safe.stored,safe.fits⟩,blocked,?_,fun _ d => d⟩
    intro _
    exact best.of_tie (safe.lookup_perm ys) no

theorem covered_keys (h : Live ds vars) (limit : Nat) :
    let s := run ds vars limit
    Safe ds vars limit s ∧ ∀ ys, ys.Sublist vars → Covered ds ys s := by
  rw [run_eq_levels]
  have final := levels_spec vars (visit ds limit) {} (Stage ds vars limit) (Covered ds)
    (by exact ⟨by constructor <;> simp,Nat.zero_le _,by simp⟩)
    (by
      intro k ys sub len s start
      obtain ⟨safe,blocked,done,preserve⟩ := advance h sub len start
      exact ⟨⟨safe,blocked,fun zs hz sz => preserve zs (start.2.2 _ hz sz)⟩,done,preserve⟩)
    (by
      intro k _ s prior level
      refine ⟨prior.1,Nat.le_succ_of_le prior.2.1,fun ys sub len => ?_⟩
      rcases Nat.lt_or_eq_of_le (show ys.length ≤ k by omega) with lt|eq
      · exact prior.2.2 _ sub lt
      · exact level _ sub eq)
  exact ⟨final.1,fun _ sub => final.2.2 _ sub (Nat.lt_succ_of_le sub.length_le)⟩

theorem all_keys (h : Live ds vars) (limit : Nat) :
    let s := run ds vars limit
    Safe ds vars limit s ∧ ∀ ys, ys.Sublist vars → Done ds ys s := by
  obtain ⟨safe,covered⟩ := covered_keys h limit
  exact ⟨safe,fun ys sub ok => covered ys sub (.inl ok)⟩

/-- Every last-test candidate uses just one lookup at the previous
level. This recovers even the keys that the iterator never visited. -/
theorem blocked_best (h : Live ds vars) (limit : Nat) {ys : List Var}
    (sub : ys.Sublist vars) (len : ys.length = min (run ds vars limit).blocked vars.length) :
    let t := (run ds vars limit).table
    Best ds ys (pick ds t ys ys) := by
  apply recurrence h sub
  intro v mem
  apply (covered_keys h limit).2 _ (List.erase_sublist.trans sub)
  right
  rw [List.length_erase_of_mem mem]
  have := List.length_pos_of_mem mem
  omega

theorem run_spec (h : Live ds vars) (limit : Nat) :
    let s := run ds vars limit
    Safe ds vars limit s ∧ Done ds vars s :=
  ⟨(all_keys h limit).1,(all_keys h limit).2 _ (.refl _)⟩

/-- At completion the keys are exactly the subsets whose cheapest
orders all change the last test. This also characterizes overflow
without assuming that the canonical prefix order is optimal. -/
theorem mem_iff_required (h : Live ds vars) (ok : (run ds vars limit).overflow = false)
    (ys : List Var) : ys ∈ (run ds vars limit).table ↔ ys.Sublist vars ∧ Required ds ys := by
  obtain ⟨safe,done⟩ := all_keys h limit
  constructor
  · intro mem
    exact ⟨(safe.stored _ mem).1,(safe.stored _ mem).2.1⟩
  · rintro ⟨sub,xs,v,rfl,never⟩
    apply Classical.byContradiction
    intro miss
    have best := done _ sub ok
    rw [lookup_miss _ xs v miss] at best
    exact never _ (safe.lookup_perm xs) best

theorem completed_iff (h : Live ds vars) (limit : Nat) :
    (run ds vars limit).overflow = false ↔ Fits ds vars limit := by
  have safe := (run_spec h limit).1
  refine ⟨fun ok => ?_,safe.fits⟩
  refine ⟨(run ds vars limit).table.keys,?_,fun ys sub req => ?_⟩
  · rw [Std.HashMap.length_keys]
    exact safe.size
  · exact Std.HashMap.mem_keys.mpr ((mem_iff_required h ok ys).mpr ⟨sub,req⟩)

theorem visits_bound (ds : List BDD) (vars : List Var) (limit : Nat) :
    (run ds vars limit).visits ≤ 2^vars.length := by
  have bound := levels_bound vars (visit ds limit) {} State.visits (by
    intro ys a
    simp only [visit]
    repeat' first | exact Nat.le_refl _ | exact Nat.le_succ _ | split)
  rw [run_eq_levels]
  simpa using bound

theorem optimal (h : Live ds vars) (sorted : vars.Pairwise Before)
    (ok : (run ds vars limit).overflow = false) :
    let a := answer ds vars (run ds vars limit)
    a.order.Perm vars ∧ a.cost = problem.cost ds a.order ∧
      ∀ ys, ys.Perm vars → a.cost ≤ problem.cost ds ys := by
  obtain ⟨p,least⟩ := (run_spec h limit).2 ok
  let ys := lookup (run ds vars limit).table vars
  have eq : price ds ys = min (count ds) (problem.cost ds ys) := capped_eq ..
  refine ⟨?_,?_,fun zs perm => Nat.le_trans (least _ perm) ?_⟩
  · simp only [answer]
    split
    · exact p
    · exact .rfl
  · change price ds ys = problem.cost ds (if price ds ys < count ds then ys else vars)
    split
    · omega
    · rw [baseline h sorted]
      omega
  · rw [price,capped_eq]
    omega

#print axioms run_eq_levels
#print axioms covered_keys
#print axioms blocked_best
#print axioms Required.improves
#print axioms mem_iff_required
#print axioms completed_iff
#print axioms run_spec
#print axioms visits_bound
#print axioms optimal
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Sparse
