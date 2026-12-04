import MachineFrames

/-! Bounded certificates for the ordinary evaluator. A fresh certificate starts at the
host driver, follows the same transition function as execution, and checks the concrete
store, detached operands, pending cleanup and retired identities after every step. -/
namespace Risp.Machine.Prefix

open Risp.Core (Module Ty Sig)
open Risp.CallMachine (Value Label Typed)
open Risp.Cleanup (Tree count forest occurrence retiredCount)

private def treeIds : Tree → List Nat
  | .hole | .copy => []
  | .atom i => [i]
  | .pair a b => treeIds a ++ treeIds b
  | .cons i a b => i :: (treeIds a ++ treeIds b)

private theorem count_tree (t : Tree) (i : Nat) : (treeIds t).count i = count i t := by
  induction t with
  | hole | copy => rfl
  | pair l r hl hr => simp [treeIds,count,hl,hr]
  | atom j => by_cases h : i = j <;> simp [treeIds,count,occurrence,h,Ne.symm]
  | cons j l r hl hr =>
    by_cases h : i = j
    · subst j; simp [treeIds,count,occurrence,hl,hr]; omega
    · simp [treeIds,count,occurrence,hl,hr,h,Ne.symm]

private theorem count_forest (ts : List Tree) (i : Nat) :
    (ts.flatMap treeIds).count i = forest i ts := by
  induction ts <;> simp_all [forest,count_tree]

private theorem count_retired (xs : List Nat) (i : Nat) : xs.count i = retiredCount i xs := by
  induction xs with
  | nil => rfl
  | cons j js ih =>
    by_cases h : i = j
    · subst j; simp [retiredCount,occurrence,ih]; omega
    · simp [retiredCount,occurrence,h,Ne.symm,ih]

def inventory (s : State) : List Nat :=
  (s.store.map fun row => Risp.OwnedStore.tokens row.2).flatMap treeIds ++
  (s.operands.map payload).flatMap treeIds ++ (s.work.flatMap deferred).flatMap treeIds ++ s.retired

theorem inventory_exact (s : State) :
    (inventory s).Perm (List.range s.nextToken) ↔ Accounted s := by
  rw [List.perm_iff_count]
  simp only [Accounted,currentAccount,inventory,List.count_append,List.count_range,count_forest]
  simp only [count_retired]

def pins (s : State) : List Address :=
  s.operands.filterMap fun
    | .shared a => some a
    | .value _ => none

def WellFormed (s : State) : Prop :=
  Accounted s ∧ RootsOK s ∧ ∀ a ∈ pins s, (observed s.store a).isSome = true

def valid (s : State) : Bool :=
  decide ((inventory s).Perm (List.range s.nextToken)) &&
  decide ((s.store.map Prod.fst).Nodup) && (s.store.map Prod.fst).all (· < s.nextRoot) &&
  (pins s).all (fun a => (observed s.store a).isSome)

theorem valid_iff (s : State) : valid s = true ↔ WellFormed s := by
  simp [valid,WellFormed,RootsOK,Bool.and_eq_true,List.all_eq_true,inventory_exact,and_assoc]

private theorem host_shared (h : Risp.Host.decodeArgs root fresh fs xs = some actuals)
    (mem : a ∈ actuals) (shared : hostOperand a = .shared addr) :
    addr = ⟨a.root,[],[]⟩ ∧ a.backing.isSome := by
  induction xs generalizing root fresh fs actuals with
  | nil =>
    cases fs <;> simp [Risp.Host.decodeArgs] at h
    subst actuals; contradiction
  | cons x xs ih =>
    cases fs with
    | nil => contradiction
    | cons f fs =>
      by_cases good : x.valid = true ∧ f.ty = x.type
      · cases rest : Risp.Host.decodeArgs (root+1) (fresh+x.size) fs xs with
        | none => simp [Risp.Host.decodeArgs,guard,good,rest] at h
        | some tail =>
          simp [Risp.Host.decodeArgs,guard,good,rest] at h
          subst actuals
          rcases List.mem_cons.mp mem with rfl | later
          · by_cases mode : f.mode = .shared <;> simp_all [hostOperand,Risp.Host.pass]
          · exact ih rest later
      · simp [Risp.Host.decodeArgs,guard,good,failure] at h

private theorem lookup_backing (args : List Risp.Host.Actual) (unique : (args.map (·.root)).Nodup)
    (member : a ∈ args) : (args.map hostBacking).lookup a.root = some (hostBacking a).2 := by
  induction args with
  | nil => contradiction
  | cons b rest ih =>
    rcases List.nodup_cons.mp unique with ⟨miss,unq⟩
    rcases List.mem_cons.mp member with rfl | later
    · simp [hostBacking]
    · have ne : a.root ≠ b.root := by
        intro eq; apply miss; change b.root ∈ _; rw [←eq]; exact List.mem_map_of_mem later
      simp [List.lookup_cons,hostBacking,beq_eq_false_iff_ne.mpr ne,ih unq later]

/-- A valid request establishes the *whole* executable state invariant before
the first transition, including fresh shared host arguments and zero fuel. -/
theorem initial_wellFormed (request : initial m label xs = .ok s) : WellFormed s := by
  obtain ⟨keys,account⟩ := initial_safe request
  simp only [initial] at request
  split at request
  next sig args result =>
    simp only [pure,Except.pure,Except.ok.injEq] at request
    subst s
    obtain ⟨_,_,decoded⟩ := Risp.Host.request_parts result
    change (args.map hostBacking).map Prod.fst = _ at keys
    have uniq : ((args.map hostBacking).map Prod.fst).Nodup := by rw [keys]; exact List.nodup_range' 1
    refine ⟨account,⟨uniq,?_⟩,?_⟩
    · intro r member
      rw [keys] at member
      have lengthEq : args.length = xs.length := by simpa using congrArg List.length keys
      change r < args.length
      simpa [lengthEq] using (List.mem_range'_1.mp member).2
    · intro addr member
      obtain ⟨op,inside,h⟩ := List.mem_filterMap.mp member
      obtain ⟨a,amem,hOp⟩ := List.mem_map.mp inside
      rw [List.mem_reverse] at amem
      cases op with
      | value v => contradiction
      | shared q =>
        change some q = some addr at h
        cases h
        obtain ⟨rfl,live⟩ := host_shared decoded amem hOp
        obtain ⟨v,back⟩ := Option.isSome_iff_exists.mp live
        have entryEq := lookup_backing args (by simpa [hostBacking,List.map_map,Function.comp_def] using uniq) amem
        simp [observed,entryEq,hostBacking,back,Risp.OwnedStore.atPath,Risp.OwnedStore.unpack_pack]
  next => contradiction

deriving instance DecidableEq for Value

/-- An actual held while later arguments or a nested call are evaluated must
still denote exactly the same value in the next state, including datum identities. -/
def PinnedStep (s t : State) : Prop :=
  ∀ a ∈ pins s, observed s.store a = observed t.store a

def pinsPreserved (s t : State) : Bool :=
  (pins s).all (fun a => decide (observed s.store a = observed t.store a))

theorem pinsPreserved_iff (s t : State) : pinsPreserved s t = true ↔ PinnedStep s t := by
  simp [pinsPreserved,PinnedStep,List.all_eq_true]

inductive CheckedPath (m : Module) : Nat → State → State → Prop where
  | stop : WellFormed s → CheckedPath m 0 s s
  | more : WellFormed s → transition m s = .ok t → PinnedStep s t →
      CheckedPath m n t u → CheckedPath m (n+1) s u

/-- Count actual VM transitions. Halting before the fuel expires is allowed. -/
inductive Path (m : Module) : Nat → State → State → Prop where
  | stop : Path m 0 s s
  | more : transition m s = .ok t → Path m n t u → Path m (n+1) s u

theorem CheckedPath.prefix (safe : CheckedPath m n s u) (p : Path m k s t) (within : k ≤ n) :
    WellFormed t ∧ (k < n → ∃ v, transition m t = .ok v ∧ PinnedStep t v ∧ WellFormed v) := by
  induction safe generalizing k t with
  | stop ok =>
    cases p with
    | stop => exact ⟨ok, by omega⟩
    | more => omega
  | more ok next keeps tail ih =>
    cases p with
    | stop =>
      exact ⟨ok,fun _ => ⟨_,next,keeps,(ih Path.stop (by omega)).1⟩⟩
    | more step rest =>
      rw [next] at step
      cases step
      obtain ⟨wf,can⟩ := ih rest (by omega)
      exact ⟨wf,fun h => can (by omega)⟩

structure Span (m : Module) (s : State) (fuel : Nat) where
  steps : Nat
  last : State
  path : CheckedPath m steps s last
  bounded : steps ≤ fuel
  endpoint : steps = fuel ∨ (returned last).isSome

def inspect (m : Module) (fuel : Nat) (s : State) : Except String (Span m s fuel) := do
  if h : valid s = true then
    let ok := (valid_iff s).1 h
    match fuelEq : fuel with
    | 0 => return ⟨0,s,.stop ok,Nat.zero_le _,.inl fuelEq.symm⟩
    | k+1 =>
      if done : (returned s).isSome then return ⟨0,s,.stop ok,Nat.zero_le _,.inr done⟩
      else
        match stepEq : transition m s with
        | .error msg => throw msg
        | .ok t =>
          if pinEq : pinsPreserved s t = true then
            let tail ← inspect m k t
            return ⟨tail.steps+1,tail.last,.more ok stepEq ((pinsPreserved_iff s t).1 pinEq) tail.path,
              by rw [fuelEq]; exact Nat.succ_le_succ tail.bounded,
              tail.endpoint.imp (fun e => (congrArg Nat.succ e).trans fuelEq.symm) id⟩
          else throw "CertificateError: pending shared operand changed"
  else throw "CertificateError: invalid token inventory, owner roots or pending shared operand"



private theorem not_final_of_step (stepOk : transition m s = .ok t) : returned s = none := by
  cases hw : s.work with
  | nil => simp [transition,hw] at stepOk
  | cons task rest => simp [returned,hw]

private theorem checked_length (safe : CheckedPath m n s u) (halt : returned u = some value)
    (p : Path m k s t) : k ≤ n := by
  induction safe generalizing k t with
  | stop _ =>
    cases p with
    | stop => exact Nat.le_refl _
    | more stepOK _ => rw [not_final_of_step stepOK] at halt; contradiction
  | more _ next _ _ ih =>
    cases p with
    | stop => exact Nat.zero_le _
    | more stepOK rest =>
      rw [next] at stepOK
      cases stepOK
      exact Nat.succ_le_succ (ih halt rest)

theorem CheckedPath.real_return (safe : CheckedPath m n s t) (ret : returned t = some v) :
    run m (n + spare) s = .ok v := by
  induction safe with
  | stop ok =>
    cases spare <;> simp [run,ret,pure,Except.pure]
  | more ok stepOK kept tail ih =>
    rw [Nat.succ_add]
    simp [run,not_final_of_step stepOK,step,StateT.run,stepOK,bind,Except.bind,pure,Except.pure,ih ret]

theorem CheckedPath.exhausted (safe : CheckedPath m n s t) (ret : returned t = none) :
    run m n s = .error "Limit(runtime)" := by
  induction safe with
  | stop ok => simp [run,ret]
  | more ok stepOK kept tail ih =>
    simp [run,not_final_of_step stepOK,step,StateT.run,stepOK,bind,Except.bind,pure,Except.pure,ih ret]

inductive Ending (m : Module) (ty : Ty) (s : State) where
  | pending (active : returned s = none)
  | done (value : Value) (result : returned s = some value) (typed : Typed m.program.globals value ty)

/-- The instantiated signature and initial machine state are obtained from the same
module and original portable request supplied to this operation. -/
structure Call (m : Module) (label : Label) (inputs : List Risp.Host.Input) (fuel : Nat) where
  signature : Sig
  signatureOf : label.signature m.program.globals = some signature
  portable : Risp.Host.portable signature.result = true
  start : State
  initialized : initial m label inputs = .ok start
  span : Span m start fuel
  ending : Ending m signature.result span.last

def certify (m : Module) (label : Label) (inputs : List Risp.Host.Input) (fuel : Nat) :
    Except String (Call m label inputs fuel) := do
  match initEq : initial m label inputs with
  | .error msg => throw msg
  | .ok start =>
    match sigEq : label.signature m.program.globals with
    | none => throw "InterfaceError: missing ground signature"
    | some sig =>
      if host : Risp.Host.portable sig.result then
        let span ← inspect m fuel start
        match resultEq : returned span.last with
        | none => return ⟨sig,sigEq,host,start,initEq,span,.pending resultEq⟩
        | some v =>
          match Risp.CallMachine.valueType m.program.globals v with
          | some ⟨ty,⟨typeOK⟩⟩ =>
            if same : ty = sig.result then
              return ⟨sig,sigEq,host,start,initEq,span,.done v resultEq (same ▸ typeOK)⟩
            else throw "CertificateError: returned value disagrees with the ground signature"
          | none => throw "CertificateError: invalid returned value"
      else throw "InterfaceError: nonportable result"

/-- The token, root and buffered-descriptor invariants hold along every concrete
VM execution through the certified bound. Determinism gives the same states even
when the path is supplied by another execution of the ordinary interpreter. -/
theorem call_prefix (c : Call m label inputs fuel) (p : Path m k c.start t)
    (within : k ≤ c.span.steps) :
    WellFormed t ∧ (k < c.span.steps →
      ∃ v, transition m t = .ok v ∧ PinnedStep t v ∧ WellFormed v) :=
  c.span.path.prefix p within

/-- Once a terminating call is certified, *all* its reachable states satisfy the
invariant, with no a priori bound on the length of the supplied execution. -/
theorem terminating_prefix (c : Call m label inputs fuel)
    (halt : returned c.span.last = some value) (p : Path m k c.start t) :
    WellFormed t := (call_prefix c p (checked_length c.span.path halt p)).1

theorem call_outcome (c : Call m label inputs fuel) :
    (c.span.steps = fuel ∧ run m fuel c.start = .error "Limit(runtime)") ∨
    ∃ v x, run m fuel c.start = .ok v ∧ Typed m.program.globals v c.signature.result ∧
      Risp.Host.encode v = some x ∧ x.type = c.signature.result ∧ x.valid = true := by
  cases c.ending with
  | pending active =>
    have used := c.span.endpoint.resolve_right (by simp [active])
    exact .inl ⟨used,(congrArg (fun n => run m n c.start) used.symm).trans (c.span.path.exhausted active)⟩
  | done v ret typeOK =>
    obtain ⟨x,encoded,ground,validValue⟩ := Risp.Host.encode_portable typeOK c.portable
    have full := c.span.path.real_return (spare := fuel - c.span.steps) ret
    have bound := c.span.bounded
    have eq : c.span.steps + (fuel - c.span.steps) = fuel := by omega
    rw [eq] at full
    exact .inr ⟨v,x,full,typeOK,encoded,ground,validValue⟩

#print axioms initial_wellFormed
#print axioms inventory_exact
#print axioms valid_iff
#print axioms call_prefix
#print axioms terminating_prefix
#print axioms call_outcome

end Risp.Machine.Prefix
