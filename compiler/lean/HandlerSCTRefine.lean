import HandlerSCTCut
import HandlerSCTFrontierBound
import HandlerSCTExchange
import HandlerSCTSuffix

/-!
Depth-first branch and bound after a cut with unequal bounds. Start
with its best full order. Every retained prefix pays its capped price
plus a lower bound for its remaining decisions. All branches share a single budget.
If an unpruned prefix would exceed it, refuse to certify any order.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Refine

structure State where
  best : Cut.Choice
  visits : Nat := 0
  checks : Nat := 0
  failed : Bool := false
  saved : Suffix.Table := {}

structure Report where
  answer : Option Space.Result
  visits : Nat
  deriving Repr

abbrev Solver := List Var → List Var → State → State

/-- Keep a test unless a retained sibling can replace it by a single
swap preserving the root set. No transitivity assumption is needed. -/
def representatives (ds : List BDD) : List Var → List Var
  | [] => []
  | v :: vs =>
    let kept := representatives ds vs
    if kept.any (Exchange.check ds v) then kept else v :: kept

theorem representatives_spec (ds : List BDD) (vs : List Var) :
    (representatives ds vs).Sublist vs ∧
    ∀ v ∈ vs, ∃ w ∈ representatives ds vs, Exchange.check ds v w = true := by
  induction vs with
  | nil => exact ⟨.refl _,by simp⟩
  | cons v vs ih =>
    rw [representatives]
    split
    · rename_i hit
      refine ⟨ih.1.cons _,?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | m
      · exact List.any_eq_true.mp hit
      · exact ih.2 _ m
    · refine ⟨ih.1.cons_cons _,?_⟩
      intro u hu
      rcases List.mem_cons.mp hu with rfl | m
      · exact ⟨_,List.mem_cons_self,by simp [Exchange.check]⟩
      · obtain ⟨w,hw,check⟩ := ih.2 _ m
        exact ⟨w,List.mem_cons_of_mem _ hw,check⟩

def children (f : Solver) (front rest : List Var) : List Var → State → State
  | [], s => s
  | v :: vs, s =>
    if s.failed then s
    else children f front rest vs (f (front ++ [v]) (rest.erase v) s)

def search (ds : List BDD) (budget : Nat) : Nat → Solver
  | 0 => fun _ _ s => {s with failed := true}
  | fuel+1 => fun front rest s =>
    let c := Sparse.price ds front
    let seen := {s with checks := s.checks + 1}
    if s.best.cost ≤ c + Suffix.bound s.saved rest then seen
    else if s.best.cost ≤ c + Frontier.bound ds front rest c s.best.cost then seen
    else if budget ≤ s.visits then {seen with failed := true}
    else
      let next := {seen with visits := s.visits + 1}
      if rest.isEmpty then {next with best := ⟨front,c,0⟩}
      else
        let out := children (search ds budget fuel) front rest (representatives ds rest) next
        let limit := Suffix.capacity (front.length + rest.length) (count ds)
        {out with saved := Suffix.save out.saved limit rest out.best.cost c out.failed}

def start (ds : List BDD) (xs : List Var) (b : Cut.Report) :=
  search ds (2^xs.length) (xs.length+1) [] xs {best := b.toChoice}

def scan (ds : List BDD) (xs : List Var) (b : Cut.Report) : Report :=
  let out := start ds xs b
  let answer := if out.failed then none else some ⟨out.best.order,out.best.cost,0,0⟩
  ⟨answer,out.visits⟩

variable {ds : List BDD} {xs front rest : List Var} {s t : State} {f : Solver}

structure Ready (ds : List BDD) (xs : List Var) (best : Cut.Choice) (saved : Suffix.Table) :
    Prop extends Cut.Valid ds xs best where
  safe : Suffix.Valid ds xs saved

structure Improves (ds : List BDD) (xs : List Var) (s t : State) : Prop where
  valid : Ready ds xs t.best t.saved
  cheaper : t.best.cost ≤ s.best.cost
  sticky : t.failed = false → s.failed = false

def Correct (ds : List BDD) (xs : List Var) (f : Solver) :=
  ∀ (front rest : List Var), (front ++ rest).Perm xs → ∀ s, Ready ds xs s.best s.saved →
    Improves ds xs s (f front rest s) ∧
    ((f front rest s).failed = false → ∀ tail, tail.Perm rest →
      (f front rest s).best.cost ≤ problem.cost ds (front ++ tail))

private theorem children_correct (ok : Correct ds xs f)
    (perm : (front ++ rest).Perm xs) (vs : List Var) (sub : vs ⊆ rest)
    (valid : Ready ds xs s.best s.saved) :
    let out := children f front rest vs s
    Improves ds xs s out ∧
    (out.failed = false → ∀ v ∈ vs, ∀ tail, tail.Perm (rest.erase v) →
      out.best.cost ≤ problem.cost ds (front ++ v :: tail)) := by
  induction vs generalizing s with
  | nil => exact ⟨⟨valid,Nat.le_refl _,id⟩,by simp⟩
  | cons v vs ih =>
    rw [children]
    split
    · rename_i stop
      exact ⟨⟨valid,Nat.le_refl _,id⟩,by simp [stop]⟩
    have p : ((front ++ [v]) ++ rest.erase v).Perm xs := by
      rw [List.append_assoc]
      exact ((List.perm_cons_erase (sub List.mem_cons_self)).symm.append_left front).trans perm
    obtain ⟨first,head⟩ := ok _ _ p s valid
    obtain ⟨more,others⟩ := ih (fun _ hm => sub (List.mem_cons_of_mem _ hm)) first.valid
    refine ⟨⟨more.valid,Nat.le_trans more.cheaper first.cheaper,first.sticky ∘ more.sticky⟩,?_⟩
    intro done w mem tail pt
    rcases List.mem_cons.mp mem with rfl | hm
    · have lower := head (more.sticky done) tail pt
      rw [List.append_assoc] at lower
      exact Nat.le_trans more.cheaper lower
    · exact others done w hm tail pt

theorem correct (h : Live ds xs) (budget fuel : Nat) :
    Correct ds xs (search ds budget fuel) := by
  induction fuel with
  | zero =>
    intro front rest p s valid
    exact ⟨⟨valid,Nat.le_refl _,by simp [search]⟩,by simp [search]⟩
  | succ k ih =>
    intro front rest p s valid
    simp only [search]
    split
    · rename_i low
      refine ⟨⟨valid,Nat.le_refl _,id⟩,?_⟩
      intro _ tail pt
      exact Nat.le_trans low (valid.safe.lower p pt)
    split
    · rename_i low
      refine ⟨⟨valid,Nat.le_refl _,id⟩,?_⟩
      intro _ tail pt
      exact Nat.le_trans low (Frontier.lower h p pt s.best.cost)
    split
    · exact ⟨⟨valid,Nat.le_refl _,by simp⟩,by simp⟩
    rename_i cheap room
    split
    · rename_i empty
      have nil : rest = [] := by simpa using empty
      subst rest
      rw [List.append_nil] at p
      have cap := valid.cap
      simp only [Sparse.price,Sparse.capped_eq,Frontier.nil,Nat.add_zero] at cheap ⊢
      refine ⟨⟨⟨⟨p,by simp only; omega,Nat.min_le_left ..,Nat.zero_le _⟩,valid.safe⟩,
        by simp only; omega,id⟩,?_⟩
      intro _ tail pt
      rw [List.perm_nil.mp pt,List.append_nil]
      exact Nat.min_le_right ..
    · rename_i nonempty
      let next := {s with checks := s.checks+1,visits := s.visits+1}
      obtain ⟨sub,cover⟩ := representatives_spec ds rest
      obtain ⟨win,all⟩ := children_correct ih p _ sub.subset (s := next) valid
      let out := children (search ds budget k) front rest (representatives ds rest) next
      have complete : out.failed = false → ∀ tail, tail.Perm rest →
          out.best.cost ≤ problem.cost ds (front ++ tail) := by
        intro done tail pt
        cases tail with
        | nil => simp [← List.perm_nil.mp pt.symm] at nonempty
        | cons v vs =>
          have mem := pt.subset List.mem_cons_self
          obtain ⟨w,hw,eq⟩ := cover v mem
          have other := sub.subset hw
          obtain ⟨_,nd,fresh⟩ := List.nodup_append.mp (p.symm.nodup h.once)
          have same : front.map (Exchange.swap v w) = front := by
            refine Eq.trans (List.map_congr_left (g := id) ?_) (List.map_id _)
            exact fun u hu => Exchange.swap_other (fresh u hu _ mem) (fresh u hu _ other)
          have cost := Exchange.cost h eq ((pt.append_left front).trans p)
          rw [List.map_append,same,List.map_cons,Exchange.swap_left] at cost
          have perm := ((pt.map (Exchange.swap v w)).trans
            (Exchange.perm v w rest nd mem other)).trans (List.perm_cons_erase other)
          rw [List.map_cons,Exchange.swap_left] at perm
          rw [← cost]
          exact all done w hw _ perm.cons_inv
      have saved := win.valid.safe.save h p win.valid.cap complete
      exact ⟨⟨⟨win.valid.toValid,saved⟩,win.cheaper,win.sticky⟩,complete⟩

theorem optimal (h : Live ds xs) {b : Cut.Report} (valid : Cut.Valid ds xs b.toChoice)
    {a : Space.Result} (found : (scan ds xs b).answer = some a) :
    a.order.Perm xs ∧ a.cost = problem.cost ds a.order ∧
      (∀ ys, ys.Perm xs → a.cost ≤ problem.cost ds ys) ∧ a.work = 0 ∧ a.peak = 0 := by
  obtain ⟨good,all⟩ := correct h (2^xs.length) (xs.length+1) [] xs .rfl {best := b.toChoice}
    ⟨valid,Suffix.empty ..⟩
  simp only [scan] at found
  split at found
  · contradiction
  · rename_i passed
    cases found
    exact ⟨good.valid.perm,good.valid.cost,all (Bool.eq_false_iff.mpr passed),rfl,rfl⟩

/-- A call consumes at most one price check. Each expanded node
provides credit for at most n more checks by its children. -/
def Work (budget n allowance : Nat) (s t : State) :=
  t.visits ≤ budget ∧ t.checks + n*s.visits ≤ s.checks + n*t.visits + allowance

private theorem children_work (budget n : Nat)
    (bound : ∀ front rest : List Var, rest.length ≤ n → ∀ s, s.visits ≤ budget →
      Work budget n 1 s (f front rest s))
    (front rest : List Var) (size : rest.length ≤ n) (vs : List Var) (cap : s.visits ≤ budget) :
    Work budget n vs.length s (children f front rest vs s) := by
  induction vs generalizing s with
  | nil => exact ⟨cap,Nat.le_refl _⟩
  | cons v vs ih =>
    rw [children]
    split
    · exact ⟨cap,Nat.le_add_right _ _⟩
    · have le := Nat.le_trans (List.length_erase_le (a := v) (l := rest)) size
      obtain ⟨first,head⟩ := bound (front ++ [v]) _ le s cap
      obtain ⟨last,tail⟩ := ih first
      exact ⟨last,by rw [List.length_cons]; omega⟩

theorem search_work (ds : List BDD) (budget n fuel : Nat) :
    ∀ front rest : List Var, rest.length ≤ n → ∀ s, s.visits ≤ budget →
      Work budget n 1 s (search ds budget fuel front rest s) := by
  induction fuel with
  | zero =>
    intro front rest size s cap
    exact ⟨cap,Nat.le_add_right _ _⟩
  | succ k ih =>
    intro front rest size s cap
    simp only [search]
    split
    · exact ⟨cap,by simp only; omega⟩
    split
    · exact ⟨cap,by simp only; omega⟩
    split
    · exact ⟨cap,by simp only; omega⟩
    rename_i cheaper space
    have ok : s.visits + 1 ≤ budget := by omega
    split
    · exact ⟨ok,by simp only [Nat.mul_succ]; omega⟩
    · obtain ⟨last,more⟩ := children_work budget n ih front rest size (representatives ds rest)
        (s := {s with checks := s.checks+1,visits := s.visits+1}) ok
      have len := (representatives_spec ds rest).1.length_le
      simp only [Nat.mul_succ] at more
      exact ⟨last,by simp only; omega⟩

theorem resources (ds : List BDD) (xs : List Var) (b : Cut.Report) :
    let t := start ds xs b
    t.visits ≤ 2^xs.length ∧ t.checks ≤ xs.length*t.visits + 1 := by
  obtain ⟨le,work⟩ := search_work ds (2^xs.length) xs.length (xs.length+1)
    [] xs (Nat.le_refl _) {best := b.toChoice} (Nat.zero_le _)
  exact ⟨le,by simpa [start] using work⟩

theorem visits_bound (ds : List BDD) (xs : List Var) (b : Cut.Report) :
    (scan ds xs b).visits ≤ 2^xs.length := (resources ds xs b).1

/-- Ignore pruning and permit every sibling. Depth counts nested prefix
searches. Each sibling loop at a given depth iterates over a sublist of
the remaining tests and retains no residual decision diagrams. -/
inductive Frame (xs : List Var) : List Var → List Var → Nat → Prop
  | root : Frame xs [] xs 1
  | child {front rest v depth} (parent : Frame xs front rest depth) (mem : v ∈ rest) :
      Frame xs (front ++ [v]) (rest.erase v) (depth+1)

theorem Frame.shape {depth : Nat} (f : Frame xs front rest depth) :
    (front ++ rest).Perm xs ∧ depth = front.length+1 := by
  induction f with
  | root => exact ⟨.rfl,rfl⟩
  | @child front rest v depth parent mem ih =>
    rw [List.append_assoc]
    exact ⟨((List.perm_cons_erase mem).symm.append_left front).trans ih.1,by simp [ih.2]⟩

/-- Bound every price calculation and all pending search depths. The
price traversal returns a number before any nested prefix is tried.
Even retaining every sibling-loop call adds at most (n+1)² frames. -/
theorem frame_space (h : Live ds xs) {depth : Nat} (f : Frame xs front rest depth) :
    let width := ds.length + count ds
    let n := xs.length
    let c := Sparse.cappedProfile ds front (count ds)
    depth ≤ n+1 ∧ rest.length ≤ n ∧ c.value = Sparse.price ds front ∧
      c.steps ≤ n ∧ c.roots ≤ (3*n+1)*width ∧ c.misses ≤ n*(width*count ds) := by
  obtain ⟨p,d⟩ := f.shape
  have len := p.length_eq
  rw [List.length_append] at len
  have size : front.length ≤ xs.length := by omega
  obtain ⟨eq,steps,roots,_,misses⟩ := Sparse.capped_resources h front (Nat.le_refl _)
  exact ⟨by omega,by omega,eq,Nat.le_trans steps size,
    Nat.le_trans roots (Nat.mul_le_mul_right _ (Nat.add_le_add_right (Nat.mul_le_mul_left _ size) _)),
    Nat.le_trans misses (Nat.mul_le_mul_right _ size)⟩

#print axioms representatives_spec
#print axioms frame_space
#print axioms optimal
#print axioms visits_bound
#print axioms resources
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Refine
