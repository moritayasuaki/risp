import HandlerSCTLevels
import HandlerSCTPrefix

/-!
Exact prefix DP with a sparse table. A missing key at a completed level
means its input order is optimal at the capped price. When the table fills,
report overflow explicitly. The caller must discard an incomplete answer.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Sparse

structure State where
  table : Table := {}
  visits : Nat := 0
  overflow : Bool := false

def visit (ds : List BDD) (limit : Nat) (ys : List Var) (s : State) : State :=
  let a := {s with visits := s.visits+1}
  if s.overflow then a else
    let best := pick ds s.table ys ys
    if price ds best < price ds ys then
      if s.table.size < limit ∨ ys ∈ s.table then
        {a with table := s.table.insert ys best}
      else {a with overflow := true}
    else a

def run (ds : List BDD) (xs : List Var) (limit : Nat) :=
  levels xs (visit ds limit) {}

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

def Fits (ds : List BDD) (vars : List Var) (limit : Nat) : Prop :=
  ∃ keys : List (List Var), keys.length ≤ limit ∧
    ∀ ys, ys.Sublist vars → Improves ds ys → ys ∈ keys

structure Safe (ds : List BDD) (vars : List Var) (limit : Nat) (s : State) : Prop where
  size : s.table.size ≤ limit
  stored : ∀ ys ∈ s.table, ys.Sublist vars ∧ Improves ds ys ∧ Best ds ys (lookup s.table ys)
  fits : Fits ds vars limit → s.overflow = false

variable {ds : List BDD} {vars xs ys : List Var} {s : State} {limit k : Nat}

def Done (ds : List BDD) (ys : List Var) (s : State) : Prop :=
  s.overflow = false → Best ds ys (lookup s.table ys)

def Stage (ds : List BDD) (vars : List Var) (limit k : Nat) (s : State) : Prop :=
  Safe ds vars limit s ∧ ∀ ys, ys.Sublist vars → ys.length < k → Done ds ys s

private theorem room (safe : Safe ds vars limit s) (sub : ys.Sublist vars)
    (better : Improves ds ys) (fit : Fits ds vars limit) :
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

private theorem stored_at (t : Table) (key order : List Var) :
    lookup (t.insert key order) key = order := by simp [lookup]

private theorem elsewhere {key zs : List Var} (ne : key ≠ zs) (t : Table) (order : List Var) :
    lookup (t.insert key order) zs = lookup t zs := by
  simp [lookup,Std.HashMap.getElem?_insert,ne]

private theorem advance (h : Live ds vars) (sub : ys.Sublist vars) (len : ys.length = k)
    (stage : Stage ds vars limit k s) :
    let a := visit ds limit ys s
    Safe ds vars limit a ∧ Done ds ys a ∧ ∀ zs, Done ds zs s → Done ds zs a := by
  obtain ⟨safe,prior⟩ := stage
  dsimp only [visit]
  split
  · rename_i overflow
    exact ⟨⟨safe.size,safe.stored,safe.fits⟩,fun eq => by simp_all,fun _ done => done⟩
  rename_i live
  have ok := Bool.eq_false_iff.mpr live
  have best := recurrence (t := s.table) h sub (by
    intro v mem
    apply prior _ (List.erase_sublist.trans sub) _ ok
    rw [List.length_erase_of_mem mem]
    have := List.length_pos_of_mem mem
    omega)
  split
  · rename_i win
    have better : Improves ds ys :=
      ⟨_,best.1,by simpa only [price,capped_eq] using win⟩
    split
    · rename_i space
      refine ⟨⟨?_,?_,safe.fits⟩,?_,?_⟩
      · simp only [Std.HashMap.size_insert]
        split
        · exact safe.size
        · exact space.resolve_right (by assumption)
      · intro zs hit
        by_cases eq : ys = zs
        · subst zs
          exact ⟨sub,better,by simpa only [stored_at] using best⟩
        · have old := safe.stored zs ((Std.HashMap.mem_insert.mp hit).resolve_left
            (fun b => eq (beq_iff_eq.mp b)))
          exact ⟨old.1,old.2.1,by simpa only [elsewhere eq] using old.2.2⟩
      · intro _
        simpa only [stored_at] using best
      · intro zs done success
        by_cases eq : ys = zs
        · subst zs
          simpa only [stored_at] using best
        · simpa only [elsewhere eq] using done success
    · rename_i full
      exact ⟨⟨safe.size,safe.stored,fun fit => (full (room safe sub better fit)).elim⟩,
        fun eq => by contradiction,fun _ _ eq => by contradiction⟩
  · rename_i no
    refine ⟨⟨safe.size,safe.stored,safe.fits⟩,?_,fun _ d => d⟩
    intro _
    by_cases mem : ys ∈ s.table
    · exact (safe.stored ys mem).2.2
    · simpa only [lookup,Std.HashMap.getElem?_eq_none mem,Option.getD_none] using
        default_best best no

theorem run_spec (h : Live ds vars) (limit : Nat) :
    let s := run ds vars limit
    Safe ds vars limit s ∧ Done ds vars s := by
  have final := levels_spec vars (visit ds limit) {} (Stage ds vars limit) (Done ds)
    (by exact ⟨by constructor <;> simp,by simp⟩)
    (by
      intro k ys sub len s start
      obtain ⟨safe,done,preserve⟩ := advance h sub len start
      exact ⟨⟨safe,fun zs hz sz => preserve zs (start.2 _ hz sz)⟩,done,preserve⟩)
    (by
      intro k _ s prior level
      refine ⟨prior.1,fun ys sub len => ?_⟩
      rcases Nat.lt_or_eq_of_le (show ys.length ≤ k by omega) with lt|eq
      · exact prior.2 _ sub lt
      · exact level _ sub eq)
  exact ⟨final.1,final.2 _ (.refl _) (Nat.lt_succ_self _)⟩

theorem visits_bound (ds : List BDD) (vars : List Var) (limit : Nat) :
    (run ds vars limit).visits ≤ 2^vars.length := by
  have bound := levels_bound vars (visit ds limit) {} State.visits (by
    intro ys a
    simp only [visit]
    repeat' first | exact Nat.le_refl _ | split)
  change (run ds vars limit).visits ≤ 0 + 2^vars.length at bound
  rwa [Nat.zero_add] at bound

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

#print axioms run_spec
#print axioms visits_bound
#print axioms optimal
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Sparse
