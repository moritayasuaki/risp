import HandlerSCTComponents
import HandlerSCTPolynomial
import HandlerSCTStructural

/-!
Minimize each independent set of roots in turn. Proper components
get their own structural check before starting a balanced search.
The whole forest has already had that opportunity in Adaptive.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Independent

structure Result extends Space.Result where
  /-- Maximum number of tests in one component, including certified components. -/
  largest : Nat
  deriving Repr

/-- Only retry certificates after splitting. One or two variables
already have constant balanced work. -/
def certificate (child : Bool) (ds : List BDD) (xs : List Var) :=
  if child && 3 ≤ xs.length && xs.length < count ds then Adaptive.shortcut ds xs else none

def single (child : Bool) (ds : List BDD) (xs : List Var) : Result :=
  let choice := match certificate child ds xs with
    | some a => Space.Result.mk a.order a.cost 0 0
    | none => Space.solve ds xs
  ⟨choice,xs.length⟩

def join (a b : Result) : Result :=
  ⟨⟨a.order ++ b.order,a.cost + b.cost,a.work + b.work,max a.peak b.peak⟩,
    max a.largest b.largest⟩

def run : Bool → Nat → List BDD → List Var → Result
  | child, 0, ds, xs => single child ds xs
  | child, n+1, ds, xs =>
    let part := partition ds xs
    let l := xs.filter part.pick
    let r := xs.filter (fun v => !part.pick v)
    if l.length = 0 ∨ r.length = 0 then single child ds xs
    else join (single true part.left l) (run true n part.right r)

def solve (ds : List BDD) (xs : List Var) := run false xs.length ds xs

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

theorem single_optimal (child : Bool) (h : Live ds xs) (sorted : xs.Pairwise Before) :
    Optimal ds xs (single child ds xs) := by
  simp only [single,certificate]
  split
  · rename_i a hit
    split at hit
    · obtain ⟨p,eq,best,_⟩ := Adaptive.shortcut_optimal h sorted hit
      exact ⟨p,eq,best⟩
    · contradiction
  · exact Space.optimal h sorted

theorem certified_component (len : 3 ≤ xs.length) (room : xs.length < count ds)
    (hit : (Adaptive.shortcut ds xs).isSome = true) :
    (single true ds xs).work = 0 := by
  obtain ⟨a,found⟩ := Option.isSome_iff_exists.mp hit
  simp [single,certificate,len,room,found]

theorem run_optimal (child : Bool) (n : Nat) (h : Live ds xs) (sorted : xs.Pairwise Before) :
    Optimal ds xs (run child n ds xs) := by
  induction n generalizing ds xs child with
  | zero => exact single_optimal child h sorted
  | succ n ih =>
    rw [run]
    split
    · exact single_optimal child h sorted
    · have s := partition_ok h
      obtain ⟨l,r⟩ := s.live h
      exact s.optimal (single_optimal true l (sorted.filter _)) (ih true r (sorted.filter _))

theorem optimal (h : Live ds xs) (sorted : xs.Pairwise Before) :
    let a := solve ds xs
    a.order.Perm xs ∧ a.cost = problem.cost ds a.order ∧
      ∀ ys, ys.Perm xs → a.cost ≤ problem.cost ds ys :=
  run_optimal false xs.length h sorted

#print axioms certified_component
#print axioms optimal
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Independent
