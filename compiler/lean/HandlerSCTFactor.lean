import HandlerSCTComponents
import HandlerSCTPolynomial

/-!
Minimize each independent set of roots in turn. The existing balanced
search runs on one component at a time, with its own original cost as
the ceiling. The result keeps no residuals or memo table between calls.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Independent

structure Result extends Space.Result where
  /-- Maximum number of variables sent to a single balanced search. -/
  largest : Nat
  deriving Repr

def single (ds : List BDD) (xs : List Var) : Result :=
  ⟨Space.solve ds xs,xs.length⟩

def join (a b : Result) : Result :=
  ⟨⟨a.order ++ b.order,a.cost + b.cost,a.work + b.work,max a.peak b.peak⟩,
    max a.largest b.largest⟩

def run : Nat → List BDD → List Var → Result
  | 0, ds, xs => single ds xs
  | n+1, ds, xs =>
    let part := partition ds xs
    let l := xs.filter part.pick
    let r := xs.filter (fun v => !part.pick v)
    if l.length = 0 ∨ r.length = 0 then single ds xs
    else join (single part.left l) (run n part.right r)

def solve (ds : List BDD) (xs : List Var) := run xs.length ds xs

variable {ds as bs : List BDD} {p : Var → Bool} {xs : List Var} {a b : Result}

def Optimal (ds : List BDD) (xs : List Var) (a : Result) : Prop :=
  a.order.Perm xs ∧ a.cost = problem.cost ds a.order ∧
    ∀ ys, ys.Perm xs → a.cost ≤ problem.cost ds ys

theorem Split.optimal (s : Split ds as bs p)
    (left : Optimal as (xs.filter p) a)
    (right : Optimal bs (xs.filter (fun v => !p v)) b) :
    Optimal ds xs (join a b) := by
  have l : ∀ v ∈ a.order, p v = true :=
    fun _ hv => (List.mem_filter.mp (left.1.mem_iff.mp hv)).2
  have r : ∀ v ∈ b.order, (!p v) = true :=
    fun _ hv => (List.mem_filter.mp (right.1.mem_iff.mp hv)).2
  have hl : a.order.filter (fun v => !p v) = [] :=
    List.filter_eq_nil_iff.mpr fun v hv => by simp [l v hv]
  have hr : b.order.filter p = [] :=
    List.filter_eq_nil_iff.mpr fun v hv => by simpa using r v hv
  refine ⟨(left.1.append right.1).trans (List.filter_append_perm p xs),?_,?_⟩
  · change a.cost + b.cost = problem.cost ds (a.order ++ b.order)
    rw [s.cost,List.filter_append,List.filter_append,hl,hr,List.filter_eq_self.mpr l,
      List.filter_eq_self.mpr r,List.nil_append,List.append_nil,left.2.1,right.2.1]
  · intro ys perm
    rw [s.cost]
    exact Nat.add_le_add (left.2.2 _ (perm.filter _)) (right.2.2 _ (perm.filter _))

theorem run_optimal (n : Nat) (h : Live ds xs) (sorted : xs.Pairwise Before) :
    Optimal ds xs (run n ds xs) := by
  induction n generalizing ds xs with
  | zero => exact Space.optimal h sorted
  | succ n ih =>
    rw [run]
    split
    · exact Space.optimal h sorted
    · have s := partition_ok h
      obtain ⟨l,r⟩ := s.live h
      exact s.optimal (Space.optimal l (sorted.filter _)) (ih r (sorted.filter _))

theorem optimal (h : Live ds xs) (sorted : xs.Pairwise Before) :
    let a := solve ds xs
    a.order.Perm xs ∧ a.cost = problem.cost ds a.order ∧
      ∀ ys, ys.Perm xs → a.cost ≤ problem.cost ds ys :=
  run_optimal xs.length h sorted

#print axioms optimal
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Independent
