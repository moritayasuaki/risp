import CoreMachine
import Replay

namespace Risp.Machine.Canonical
open Risp.Core (Module)
open Risp.Replay (Work Outcome)

/-- The physical budget is independent of LF's written derivation height. -/
abbrev Query := Nat × State
inductive Answer where
  | completed (remaining : Nat) (state : State)
  | limit

abbrev Plan := Work Query Answer

def chargedTask : Task → Option Task
  | .charge child => some child
  | _ => none

def plan (m : Module) (credit : Nat) (s : State) : Plan :=
  match s.work with
  | [] => .done (.completed credit s)
  | task::tail => match credit with
    | 0 => .done .limit
    | k+1 => match chargedTask task with
      | some child => .child (k,{s with work := [child]}) fun a => match a with
        | .completed remainder finished => plan m (min k remainder) {finished with work := tail}
        | .limit => .done .limit
      | none => match transition m s with
        | .ok next => .admin (plan m k next)
        | .error _ => .fault
termination_by credit

def rule (m : Module) (q : Query) : Plan := plan m q.1 q.2

def observe (m : Module) (height physical : Nat) (s : State) : Outcome Answer :=
  Risp.Replay.bounded (rule m) height (physical,s)

theorem replay_iff (m : Module) (height physical : Nat) (s : State) (a : Answer) :
    observe m height physical s = .ok a ↔
      ∃ h ≤ height, Risp.Replay.Returns (rule m) (physical,s) a h :=
  Risp.Replay.bounded_iff ..

theorem exact_height (d : Risp.Replay.Returns (rule m) (physical,s) a h) :
    observe m height physical s = .ok a ↔ h ≤ height := Risp.Replay.exact_threshold _ d _

/-- Finite ordinary-machine paths; these use the same transition as `Machine.run`. -/
inductive Path (m : Module) : State → State → Prop where
  | refl : Path m s s
  | next : transition m s = .ok t → Path m t u → Path m s u

private def appendWork (s : State) (more : List Task) : State := {s with work := s.work ++ more}

private theorem trans_path (p : Path m s t) (q : Path m t u) : Path m s u := by
  induction p with
  | refl => exact q
  | next e _ ih => exact .next e (ih q)

private theorem append_step (e : transition m s = .ok t) (more : List Task) :
    transition m (appendWork s more) = .ok (appendWork t more) := by
  cases hs : s.work with
  | nil => simp [transition,hs] at e
  | cons task rest =>
    cases h : (perform m task).run {s with work := []} with
    | error err => simp [transition,hs,h] at e; contradiction
    | ok out =>
      rcases out with ⟨_,out⟩
      simp [transition,hs,h,bind,Except.bind,pure,Except.pure] at e
      subst t
      simp [transition,appendWork,hs,h,bind,Except.bind,pure,Except.pure,List.append_assoc]

private theorem append_path (p : Path m s t) (more : List Task) :
    Path m (appendWork s more) (appendWork t more) := by
  induction p with
  | refl => exact .refl
  | next e _ ih => exact .next (append_step e more) ih

private theorem admin_agrees (m : Module) (ask : Query → Outcome Answer)
    (children : ∀ credit s rem out, ask (credit,s) = .ok (.completed rem out) →
      out.work = [] ∧ Path m s out) (credit : Nat) (s : State)
    (ok : Risp.Replay.drive ask (plan m credit s) = .ok (.completed rem out)) :
    out.work = [] ∧ Path m s out := by
  induction credit using Nat.strongRecOn generalizing s rem out with
  | ind credit ih =>
    cases hw : s.work with
    | nil =>
      rw [plan,hw] at ok
      cases ok
      exact ⟨hw,.refl⟩
    | cons task pending =>
      cases credit with
      | zero => rw [plan,hw] at ok; cases ok
      | succ k =>
        rw [plan,hw] at ok
        cases hc : chargedTask task with
        | none =>
          simp only [hc] at ok
          cases he : transition m s with
          | error e => rw [he] at ok; cases ok
          | ok next =>
            simp only [he,Risp.Replay.drive] at ok
            obtain ⟨empty,path⟩ := ih k (by omega) next ok
            exact ⟨empty,.next he path⟩
        | some child =>
          simp only [hc,Risp.Replay.drive] at ok
          cases ha : ask (k,{s with work := [child]}) with
          | timeout | fault => rw [ha] at ok; cases ok
          | ok reply =>
            rw [ha] at ok
            cases reply with
            | limit => cases ok
            | completed left mid =>
              obtain ⟨empty,ran⟩ := children k _ left mid ha
              obtain ⟨fin,rest⟩ := ih (min k left) (by omega) _ ok
              have ident : task = .charge child := by cases task <;> simp_all [chargedTask]
              subst task
              have first : transition m s = .ok (appendWork {s with work := [child]} pending) := by
                rw [transition,hw]
                rfl
              have ran' := append_path ran pending
              rw [show appendWork mid pending = {mid with work := pending} by simp [appendWork,empty]] at ran'
              exact ⟨fin,.next first (trans_path ran' rest)⟩

/-- A successful charged evaluation runs the ordinary recursive-call/ownership machine
    to exactly the same complete post-state, including all cleanup. -/
theorem replay_execution (ok : observe m height physical s = .ok (.completed rem out)) :
    out.work = [] ∧ Path m s out := by
  induction height generalizing s physical rem out with
  | zero => cases ok
  | succ k ih => exact admin_agrees m _ (fun n t left done h => @ih n t left done h) _ _ ok

/-- The length index counts every transition, including marker and cleanup
    transitions. A finite returning execution has a sufficient physical budget. -/
inductive Ticks (m : Module) : Nat → State → State → Prop where
  | zero : Ticks m 0 s s
  | succ : transition m s = .ok next → Ticks m n next out → Ticks m (n+1) s out

private theorem path_ticks (p : Path m s out) : ∃ n, Ticks m n s out := by
  induction p with
  | refl => exact ⟨_,.zero⟩
  | next edge _ ih => obtain ⟨n,tail⟩ := ih; exact ⟨n+1,.succ edge tail⟩

private theorem restrict_step (hw : s.work ≠ []) (edge : transition m (appendWork s tail) = .ok joined) :
    ∃ u, transition m s = .ok u ∧ joined = appendWork u tail := by
  cases hr : s.work with
  | nil => contradiction
  | cons a as =>
    cases h : (perform m a).run {s with work := []} with
    | error err => simp [transition,appendWork,hr,h,bind,Except.bind] at edge
    | ok result =>
      rcases result with ⟨_,u⟩
      have base : transition m s = .ok {u with work := u.work ++ as} := by
        simp [transition,hr,h,bind,Except.bind,pure,Except.pure]
      exact ⟨_,base,Except.ok.inj (edge.symm.trans (append_step base tail))⟩

/-- Split a finite execution where the child's local instruction stream empties.
    Its caller's pending tasks are unchanged until that boundary. -/
private theorem split_ticks (s : State) (tail : List Task)
    (p : Ticks m n (appendWork s tail) out) (empty : out.work = []) :
    ∃ left right mid, n = left + right ∧ mid.work = [] ∧ Ticks m left s mid ∧
      Ticks m right (appendWork mid tail) out := by
  induction n generalizing s out with
  | zero =>
    cases p
    have h : s.work = [] := (List.append_eq_nil_iff.mp empty).1
    exact ⟨0,0,s,rfl,h,.zero,.zero⟩
  | succ n ih =>
    by_cases stop : s.work = []
    · exact ⟨0,n+1,s,by omega,stop,.zero,p⟩
    · cases p with
      | succ edge rest =>
        obtain ⟨u,base,rfl⟩ := restrict_step stop edge
        obtain ⟨left,right,mid,sz,done,first,last⟩ := ih u rest empty
        exact ⟨left+1,right,mid,by omega,done,.succ base first,last⟩

private theorem ticks_drive (m : Module) (n : Nat) (p : Ticks m n s out) (endWork : out.work = [])
    (physical : n ≤ credit) (written : n ≤ height) :
    Risp.Replay.drive (Risp.Replay.bounded (rule m) height) (plan m credit s) =
      .ok (.completed (credit-n) out) := by
  induction n using Nat.strongRecOn generalizing s out credit height with
  | ind n ih =>
    cases p with
    | zero => simp [plan,endWork,Risp.Replay.drive]
    | @succ s next n out edge rest =>
      cases hw : s.work with
      | nil => simp [transition,hw] at edge
      | cons task pending =>
        obtain ⟨k,rfl⟩ : ∃ k, credit = k+1 := ⟨credit-1,by omega⟩
        rw [plan,hw]
        cases hc : chargedTask task with
        | none =>
          simp only [hc,edge,Risp.Replay.drive]
          simpa using ih n (by omega) rest endWork (credit := k) (height := height) (by omega) (by omega)
        | some child =>
          have ident : task = .charge child := by cases task <;> simp_all [chargedTask]
          subst task
          let childState : State := {s with work := [child]}
          have expand : transition m s = .ok (appendWork childState pending) := by rw [transition,hw]; rfl
          have atEntry := Except.ok.inj (edge.symm.trans expand)
          subst next
          obtain ⟨cl,cr,mid,lengths,empty,body,suffix⟩ := split_ticks childState pending rest endWork
          obtain ⟨h,rfl⟩ : ∃ h, height = h+1 := ⟨height-1,by omega⟩
          have first : Risp.Replay.bounded (rule m) (h+1) (k,childState) = .ok (.completed (k-cl) mid) :=
            ih cl (by omega) body empty (by omega) (by omega)
          rw [show appendWork mid pending = {mid with work := pending} by simp [appendWork,empty]] at suffix
          have last := ih cr (by omega) suffix endWork (credit := k-cl) (height := h+1) (by omega) (by omega)
          simp only [hc,Risp.Replay.drive]
          dsimp [childState] at first
          rw [first]
          simpa [Nat.min_eq_right (Nat.sub_le k cl),show k-cl-cr = k+1-(n+1) by omega] using last

theorem execution_iff_replay (endWork : out.work = []) : Path m s out ↔
    ∃ height physical rem, observe m height physical s = .ok (.completed rem out) := by
  constructor
  · intro path
    obtain ⟨n,ticks⟩ := path_ticks path
    exact ⟨n+1,n,n-n,ticks_drive m n ticks endWork (by omega) (by omega)⟩
  · rintro ⟨_,_,_,ok⟩
    exact (replay_execution ok).2

def eligible (m : Module) (name : String) : Bool :=
  match m.defs.find? (·.label == name) with
  | some d => match d.sig.params with
    | [p] => d.sig.vars.isEmpty && p.mode != .shared && p.ty == .word && d.sig.result == .word &&
               Risp.LastUse.Front.identifier name
    | _ => false
  | none => false

def outputWord : Outcome Answer → Except String UInt32
  | .timeout => throw "StaticError: exhausted written height"
  | .fault => throw "RuntimeFault: replay fault"
  | .ok .limit => throw "Limit(proof)"
  | .ok (.completed _ s) => match returned s with
    | some (.word n) => return n
    | _ => throw "RuntimeFault: expected word result"

def replayWord (m : Module) (name : String) (input : UInt32) (height physical : Nat) : Except String UInt32 :=
  if eligible m name then do
    let start ← initial m ⟨name,[]⟩ [.word input]
    outputWord (observe m height physical start)
  else throw "StaticError: ineligible core function"

theorem run_of_path (steps : Path m s t) (finish : returned t = some v) :
    ∃ k, run m k s = .ok v := by
  induction steps with
  | refl => exact ⟨0,by simp [run,finish]⟩
  | @next s t u he _ ih =>
    obtain ⟨k,h⟩ := ih finish
    cases hw : s.work with
    | nil => simp [transition,hw] at he
    | cons head tail => exact ⟨k+1,by simp [run,returned,hw,step,he,StateT.run,bind,Except.bind,pure,Except.pure,h]⟩

def executesWord (m : Module) (name : String) (n w : UInt32) : Prop :=
  ∃ start steps, initial m ⟨name,[]⟩ [.word n] = .ok start ∧ run m steps start = .ok (.word w)

theorem replay_word_runs (ok : replayWord m name n k physical = .ok w) : executesWord m name n w := by
  unfold replayWord at ok
  split at ok <;> try contradiction
  cases h : initial m ⟨name,[]⟩ [.word n] with
  | error e => simp [h,bind,Except.bind] at ok
  | ok start =>
    simp only [h,bind,Except.bind] at ok
    cases outcome : observe m k physical start with
    | timeout | fault => rw [outcome] at ok; cases ok
    | ok ans =>
      rw [outcome] at ok
      cases ans with
      | limit => cases ok
      | completed rest finished =>
        have path := (replay_execution outcome).2
        cases hr : returned finished with
        | none => simp [outputWord,hr] at ok
        | some val =>
          cases val <;> simp [outputWord,hr,pure,Except.pure] at ok
          subst w
          obtain ⟨steps,run⟩ := run_of_path path hr
          exact ⟨_,steps,h,run⟩

#print axioms execution_iff_replay
#print axioms replay_word_runs
#print axioms replay_iff
#print axioms exact_height
#print axioms replay_execution
end Risp.Machine.Canonical
