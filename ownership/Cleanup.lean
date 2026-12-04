import Std

namespace Risp.Cleanup

/-- Pair fields may be holes. Each Datum constructor owns a fresh allocated id. -/
inductive Tree where
  | hole
  | copy
  | pair (left right : Tree)
  | atom (id : Nat)
  | cons (id : Nat) (head tail : Tree)
  deriving Repr, DecidableEq

def occurrence (token id : Nat) : Nat := if token = id then 1 else 0

def count (token : Nat) : Tree → Nat
  | .hole | .copy => 0
  | .pair l r => count token l + count token r
  | .atom id => occurrence token id
  | .cons id l r => occurrence token id + count token l + count token r

def forest (token : Nat) : List Tree → Nat
  | [] => 0
  | t :: ts => count token t + forest token ts

def retiredCount (token : Nat) : List Nat → Nat
  | [] => 0
  | id :: ids => occurrence token id + retiredCount token ids

/-- The slot being replaced, the other slots and detached operands, the pending
destruction queue, and the already retired tokens form independent components. -/
structure State where
  slot : Tree
  held : List Tree
  work : List Tree
  retired : List Nat
  deriving Repr, DecidableEq

def total (s : State) (t : Nat) : Nat :=
  count t s.slot + forest t s.held + forest t s.work + retiredCount t s.retired

def Partition (allocated : Nat) (s : State) : Prop :=
  ∀ t, total s t = (if t < allocated then 1 else 0)

def complete : Tree → Bool
  | .hole => false
  | .pair l r => complete l && complete r
  | _ => true

/-- EXCHANGE installs the detached operand immediately, then starts CLEAN.
Only assignment to a mutable root can exchange an incomplete old subtree. -/
def exchange (replacement : Bool) (s : State) : Option State :=
  if replacement && !complete s.slot then none
  else match s.held with
       | [] => none
       | v :: rest => some {s with slot := v, held := rest, work := s.slot :: s.work}

theorem exchange_conserves (h : exchange mode s = some u) :
    ∀ t, total u t = total s t := by
  simp only [exchange] at h
  split at h
  · contradiction
  · split at h
    · contradiction
    · rename_i _ _ hh
      cases h
      intro t
      simp [total,hh,forest]
      omega

/-- CLEAN-ATOM and CLEAN-CONS check that the parent was never retired before. -/
def clean (s : State) : Option State :=
  match s.work with
  | [] => none
  | .hole :: rest | .copy :: rest => some {s with work := rest}
  | .pair l r :: rest => some {s with work := l :: r :: rest}
  | .atom id :: rest =>
    if id ∈ s.retired then none else some {s with work := rest, retired := id :: s.retired}
  | .cons id h t :: rest =>
    if id ∈ s.retired then none else some {s with work := h :: t :: rest, retired := id :: s.retired}

private theorem retired_pos {id : Nat} {ids : List Nat} (h : id ∈ ids) :
    retiredCount id ids > 0 := by
  induction ids with
  | nil => simp at h
  | cons j rest ih =>
    rcases List.mem_cons.mp h with rfl | mem
    · simp [retiredCount,occurrence]
      omega
    · have := ih mem
      simp only [retiredCount]
      omega

theorem cleanup_progress (ok : Partition bound s) (more : s.work ≠ []) :
    ∃ u, clean s = some u := by
  cases hw : s.work with
  | nil => contradiction
  | cons t rest =>
    cases t with
    | copy | hole | pair => simp [clean, hw]
    | atom id | cons id =>
      have fresh : id ∉ s.retired := by
        intro retired
        have spent := retired_pos retired
        have budget := ok id
        simp [total, hw, forest, count, occurrence] at budget
        split at budget <;> omega
      simp [clean,hw,fresh]

theorem cleanup_step (h : clean s = some u) :
    u.slot = s.slot ∧ u.held = s.held ∧ ∀ t, total u t = total s t := by
  cases hw : s.work with
  | nil => simp [clean,hw] at h
  | cons t rest =>
    cases t with
    | copy | hole | pair =>
      simp only [clean,hw, Option.some.injEq] at h
      cases h
      simp [total,hw,forest,count] <;> omega
    | atom id | cons id =>
      by_cases spent : id ∈ s.retired
      · simp [clean,hw,spent] at h
      · simp only [clean,hw,if_neg spent,Option.some.injEq] at h
        cases h
        simp [total,hw,forest,count,retiredCount]
        intro t
        omega

/-- Prefixes include the state immediately following exchange, all intermediate
retirements, and the final empty queue. The slot holds the new tree throughout. -/
inductive Prefix (start : State) : State → Prop where
  | entry : Prefix start start
  | step : Prefix start u → clean u = some v → Prefix start v

theorem exchange_cleanup_safety (before : Partition bound s)
    (swap : exchange mode s = some installed) (path : Prefix installed u) :
    Partition bound u ∧ u.slot = installed.slot ∧ u.held = installed.held ∧
      (u.work ≠ [] → ∃ v, clean u = some v) := by
  have initial : Partition bound installed := fun t => (exchange_conserves swap t).trans (before t)
  have stable : Partition bound u ∧ u.slot = installed.slot ∧ u.held = installed.held := by
    induction path with
    | entry => exact ⟨initial,rfl,rfl⟩
    | step _ h ih =>
      obtain ⟨slot,held,conserves⟩ := cleanup_step h
      exact ⟨fun t => (conserves t).trans (ih.1 t), slot.trans ih.2.1, held.trans ih.2.2⟩
  exact ⟨stable.1,stable.2.1,stable.2.2,cleanup_progress stable.1⟩

def size : Tree → Nat
  | .hole | .copy | .atom _ => 1
  | .pair l r | .cons _ l r => size l + size r + 1

def workSize : List Tree → Nat
  | [] => 0
  | t :: rest => size t + workSize rest

theorem clean_decreases (h : clean s = some u) : workSize u.work < workSize s.work := by
  cases hw : s.work with
  | nil => simp [clean,hw] at h
  | cons t rest =>
    cases t with
    | copy | hole | pair =>
      simp only [clean,hw,Option.some.injEq] at h
      cases h
      simp [workSize,size] <;> omega
    | atom id | cons id =>
      by_cases spent : id ∈ s.retired
      · simp [clean,hw,spent] at h
      · simp only [clean,hw,if_neg spent,Option.some.injEq] at h
        cases h
        simp [workSize,size] <;> omega

theorem cleanup_finishes (s : State) (ok : Partition bound s) :
    ∃ u, Prefix s u ∧ u.work = [] := by
  by_cases done : s.work = []
  · exact ⟨s,.entry,done⟩
  obtain ⟨next,step⟩ := cleanup_progress ok done
  have smaller := clean_decreases step
  have nextOK : Partition bound next := fun t => ((cleanup_step step).2.2 t).trans (ok t)
  obtain ⟨u,tail,empty⟩ := cleanup_finishes next nextOK
  refine ⟨u,?_,empty⟩
  clear empty
  induction tail with
  | entry => exact .step .entry step
  | step _ h ih => exact .step ih h
termination_by workSize s.work

#print axioms exchange_cleanup_safety
#print axioms cleanup_finishes

end Risp.Cleanup
