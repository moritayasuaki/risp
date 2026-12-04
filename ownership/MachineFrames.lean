import MachineSafety

namespace Risp.Machine

open Risp.Core (Module Definition Formal Ty)
open Risp.CallMachine (Value Label Typed)
open Risp.OwnedStore (Cell tokens pack valueTree)
open Risp.Cleanup (Tree count forest)

def ownedArgs : List (Nat × Operand) → Nat
  | [] => 0
  | (_,.shared _) :: rest => ownedArgs rest
  | (_,.value _) :: rest => 1 + ownedArgs rest

theorem formal_keys (start : Nat) (args : List (Nat × Operand)) :
    (formalBlock start args).owners.map Prod.fst = List.range' start (ownedArgs args) ∧
    (formalBlock start args).next = start + ownedArgs args ∧
    (formalBlock start args).locals.map Prod.fst = args.map Prod.fst := by
  induction args generalizing start with
  | nil => simp [formalBlock,ownedArgs]
  | cons arg args ih =>
    rcases arg with ⟨id,o⟩
    cases o with
    | shared a => simpa [formalBlock,ownedArgs] using ih start
    | value v =>
      obtain ⟨keys,bound,locals⟩ := ih (start+1)
      have inc : 1 + ownedArgs args = ownedArgs args + 1 := Nat.add_comm ..
      simp only [formalBlock,ownedArgs,keys,bound,locals,List.map_cons,inc,List.range']
      exact ⟨trivial,by omega,trivial⟩

theorem formal_tokens (start t : Nat) (args : List (Nat × Operand)) :
    forest t ((formalBlock start args).owners.map (fun root => tokens root.2)) =
      forest t (args.map fun r => payload r.2) := by
  induction args generalizing start with
  | nil => rfl
  | cons arg args ih =>
    rcases arg with ⟨id,o⟩
    cases o <;> simp [formalBlock,forest,payload,count,Risp.OwnedStore.pack_tokens,ih]

/-- Formal binding preserves the shared address verbatim and the owned payload
in its concrete fresh cell. Two distinct shared actuals may carry the same pin. -/
theorem formal_bindings (start : Nat) (args : List (Nat × Operand)) (mem : (binder,o) ∈ args) :
    match o with
    | .shared a => (binder,Local.handle a false) ∈ (formalBlock start args).locals
    | .value v => ∃ r, (binder,Local.owner r) ∈ (formalBlock start args).locals ∧
                        (r,pack v) ∈ (formalBlock start args).owners := by
  induction args generalizing start with
  | nil => contradiction
  | cons arg args ih =>
    rcases arg with ⟨id,actual⟩
    rcases List.mem_cons.mp mem with eq | later
    · cases eq; cases o with
      | shared => exact List.mem_cons_self
      | value => exact ⟨start,List.mem_cons_self,List.mem_cons_self⟩
    · cases actual <;> cases o
      case shared.shared =>
        exact List.mem_cons_of_mem _ (ih start later)
      case value.shared =>
        exact List.mem_cons_of_mem _ (ih (start+1) later)
      case shared.value =>
        obtain ⟨r,bound,stored⟩ := ih start later
        exact ⟨r,List.mem_cons_of_mem _ bound,stored⟩
      case value.value =>
        obtain ⟨r,bound,stored⟩ := ih (start+1) later
        exact ⟨r,List.mem_cons_of_mem _ bound,List.mem_cons_of_mem _ stored⟩

def RootsOK (s : State) := (s.store.map Prod.fst).Nodup ∧ ∀ r ∈ s.store.map Prod.fst, r < s.nextRoot

private theorem lookup_old (front : List (Nat × Cell)) (missing : r ∉ front.map Prod.fst) :
    (front ++ rest).lookup r = rest.lookup r := by
  induction front with
  | nil => rfl
  | cons arg tail ih =>
    rcases arg with ⟨k,v⟩
    simp only [List.map_cons,List.mem_cons,not_or] at missing
    simp [List.lookup_cons,beq_eq_false_iff_ne.mpr missing.1,ih missing.2]

def calleeState (s : State) (f : Definition) (label : Label) (actuals : List Operand)
    (vs : List Operand) (tail : List Task) : State :=
  let block := formalBlock s.nextRoot ((f.sig.params.map Formal.id).zip actuals)
  let added := block.owners.reverse
  let ctx : Context := ⟨block.locals.reverse,(f.sig.vars.map Prod.fst).zip label.args,s.nextActivation⟩
  {s with
    nextRoot := block.next,store := added ++ s.store,nextActivation := s.nextActivation+1,
    operands := vs,work := .charge (.eval ctx f.body) :: .leave (added.map Prod.fst) :: tail}

theorem dispatch_direct (work : s.work = .dispatch (some label) actuals.length :: tail)
    (operands : s.operands = actuals.reverse ++ vs)
    (found : m.defs.find? (·.label == label.name) = some f)
    (arity : f.sig.params.length = actuals.length) (generics : f.sig.vars.length = label.args.length) :
    transition m s = .ok (calleeState s f label actuals vs tail) := by
  simp [transition,work,perform,dispatch,bindRoots,schedule,operands,found,arity,generics,
    calleeState,get,getThe,set,modify,modifyGet,MonadStateOf.get,MonadStateOf.set,MonadStateOf.modifyGet,
    StateT.get,StateT.set,StateT.modifyGet,StateT.run,StateT.bind,StateT.pure,bind,pure,Except.bind,Except.pure]

theorem dispatch_indirect (work : s.work = .dispatch none actuals.length :: tail)
    (operands : s.operands = actuals.reverse ++ .value (.function label) :: vs)
    (found : m.defs.find? (·.label == label.name) = some f)
    (arity : f.sig.params.length = actuals.length) (generics : f.sig.vars.length = label.args.length) :
    transition m s = .ok (calleeState s f label actuals vs tail) := by
  simp [transition,work,perform,dispatch,bindRoots,schedule,pop,wordValue,operands,found,arity,generics,
    calleeState,get,getThe,set,modify,modifyGet,MonadStateOf.get,MonadStateOf.set,MonadStateOf.modifyGet,
    StateT.get,StateT.set,StateT.modifyGet,StateT.run,StateT.bind,StateT.pure,bind,pure,Except.bind,Except.pure]

def boundState (s : State) (xs : List (Nat × Operand)) : State :=
  let b := formalBlock s.nextRoot xs
  {s with nextRoot := b.next, store := b.owners.reverse ++ s.store}

/-- Installation in a lexical frame allocates disjoint roots and preserves
every old address. This applies to both calls and datum pattern matches. -/
theorem bound_roots (ok : RootsOK s) (xs : List (Nat × Operand)) :
    RootsOK (boundState s xs) ∧
      ∀ r, r < s.nextRoot → (boundState s xs).store.lookup r = s.store.lookup r := by
  obtain ⟨keys,bound,_⟩ := formal_keys s.nextRoot xs
  let fresh := (formalBlock s.nextRoot xs).owners.reverse
  have range : fresh.map Prod.fst = (List.range' s.nextRoot (ownedArgs xs)).reverse := by
    simp [fresh,List.map_reverse,keys]
  have inRange {r} (mem : r ∈ fresh.map Prod.fst) : s.nextRoot ≤ r ∧ r < s.nextRoot + ownedArgs xs := by
    rw [range,List.mem_reverse] at mem
    exact List.mem_range'_1.mp mem
  have oldBelow := ok.2
  constructor
  · refine ⟨?_,?_⟩
    · change ((fresh ++ s.store).map Prod.fst).Nodup
      rw [List.map_append,List.nodup_append]
      refine ⟨?_,ok.1,?_⟩
      · rw [range]
        exact (List.reverse_perm _).symm.nodup (List.nodup_range' 1)
      · intro a ma b mb
        have := (inRange ma).1
        have := oldBelow b mb
        omega
    · intro r mem
      change r ∈ (fresh ++ s.store).map Prod.fst at mem
      change r < (formalBlock s.nextRoot xs).next
      rw [bound]
      rw [List.map_append,List.mem_append] at mem
      rcases mem with new | old
      · exact (inRange new).2
      · exact Nat.lt_of_lt_of_le (oldBelow r old) (Nat.le_add_right ..)
  · intro r low
    apply lookup_old fresh
    intro new
    exact Nat.not_le_of_lt low (inRange new).1

theorem callee_roots (ok : RootsOK s) (f : Definition) (label : Label)
    (actuals vs : List Operand) (tail : List Task) :
    RootsOK (calleeState s f label actuals vs tail) ∧
      ∀ r, r < s.nextRoot →
        (calleeState s f label actuals vs tail).store.lookup r = s.store.lookup r := by
  exact bound_roots ok _

private theorem callee_account (ok : Accounted s) (f : Definition) (label : Label)
    (actuals vs : List Operand) (tail : List Task)
    (work : ∃ target, s.work = .dispatch target actuals.length :: tail)
    (stack : s.operands = actuals.reverse ++ vs ∨
             s.operands = actuals.reverse ++ .value (.function label) :: vs)
    (arity : f.sig.params.length = actuals.length) :
    Accounted (calleeState s f label actuals vs tail) := by
  obtain ⟨target,hw⟩ := work
  let xs := (f.sig.params.map Formal.id).zip actuals
  have actualsEq : xs.map Prod.snd = actuals := List.map_snd_zip (by simp [arity])
  intro t
  have forward := formal_tokens s.nextRoot t xs
  have sources : (xs.map fun r => payload r.2) = actuals.map payload := by
    rw [←actualsEq,List.map_map]
    rfl
  rw [sources] at forward
  dsimp only [xs] at forward
  change _ = if t < s.nextToken then 1 else 0
  rw [←ok t]
  rcases stack with hs | hs <;>
    simp [currentAccount,calleeState,List.map_append,List.map_reverse,forest_append,forest_reverse,
          payload,valueTree,count,deferred,hw,hs,forest,forward] <;> omega

/-- The actual dispatch allocates one disjoint activation, forwards the
suspended argument stack and caller continuations, and preserves the values
of every prior root. Shared arguments can alias in the caller. Indirect calls
remove the function pointer after consuming their actuals. -/
theorem machine_call_safe {actuals : List Operand} (ok : Accounted s) (roots : RootsOK s)
    (found : m.defs.find? (·.label == label.name) = some f)
    (arity : f.sig.params.length = actuals.length) (generics : f.sig.vars.length = label.args.length)
    (call : (s.work = .dispatch (some label) actuals.length :: tail ∧ s.operands = actuals.reverse ++ vs) ∨
      (s.work = .dispatch none actuals.length :: tail ∧ s.operands = actuals.reverse ++ .value (.function label)::vs)) :
    ∃ u, transition m s = .ok u ∧ Accounted u ∧ RootsOK u ∧ u.operands = vs ∧
      u.nextActivation = s.nextActivation+1 ∧
      (∀ r, r < s.nextRoot → u.store.lookup r = s.store.lookup r) ∧
      ∃ ctx rs, u.work = .charge (.eval ctx f.body) :: .leave rs :: tail ∧ ctx.activation = s.nextActivation := by
  let post := calleeState s f label actuals vs tail
  obtain ⟨fresh,unchanged⟩ := callee_roots roots f label actuals vs tail
  refine ⟨post,?_,?_,fresh,rfl,rfl,unchanged,_,_,rfl,rfl⟩
  · rcases call with ⟨hw,hs⟩ | ⟨hw,hs⟩
    · exact dispatch_direct hw hs found arity generics
    · exact dispatch_indirect hw hs found arity generics
  · rcases call with ⟨hw,hs⟩ | ⟨hw,hs⟩
    · exact callee_account ok _ _ _ _ _ ⟨_,hw⟩ (.inl hs) arity
    · exact callee_account ok _ _ _ _ _ ⟨_,hw⟩ (.inr hs) arity

private theorem resolved_target {m : Module} {label : Label}
    (sig : label.signature m.program.globals = some ground) :
    ∃ f, m.defs.find? (·.label == label.name) = some f ∧
      f.sig.params.length = ground.params.length ∧ f.sig.vars.length = label.args.length := by
  cases find : m.defs.find? (·.label == label.name) with
  | none => simp [Label.signature,Risp.Core.Module.program,find] at sig
  | some f =>
    have inst : f.sig.instantiate [] label.args = some ground := by
      simpa [Label.signature,Risp.Core.Module.program,find] using sig
    unfold Risp.Core.Sig.instantiate at inst
    by_cases arity : f.sig.vars.length = label.args.length
    · simp [guard,arity] at inst
      split at inst
      · simp_all
        subst ground
        simp
      · simp [failure] at inst
    · simp [guard,arity,failure] at inst

theorem input_lengths {fs : List Formal} {inputs : List Risp.Host.Input}
    (ok : Risp.Host.decodeArgs root fresh fs inputs = some actuals) :
    fs.length = inputs.length ∧ actuals.length = inputs.length := by
  induction fs generalizing root fresh inputs actuals with
  | nil =>
    cases inputs <;> simp [Risp.Host.decodeArgs] at ok
    subst actuals; simp
  | cons f rest ih =>
    cases inputs with
    | nil => contradiction
    | cons x xs =>
      by_cases allowed : x.valid = true ∧ f.ty = x.type
      · cases inner : Risp.Host.decodeArgs (root+1) (fresh+x.size) rest xs with
        | none => simp [Risp.Host.decodeArgs,guard,allowed,inner] at ok
        | some tail =>
          simp [Risp.Host.decodeArgs,guard,allowed,inner] at ok
          subst actuals
          simpa using ih inner
      · simp [Risp.Host.decodeArgs,guard,allowed,failure] at ok

theorem thread_actuals (m : Module) (s : State) (inputs : List Risp.Host.Input) (tail : List Task) :
    Execution m {s with work := inputs.map (fun _ => .charge .hostActual) ++ tail}
      {s with work := tail} := by
  induction inputs with
  | nil => exact .stop
  | cons x xs ih =>
    apply Execution.more (t := {s with work := .hostActual :: xs.map (fun _ => .charge .hostActual) ++ tail})
    · rfl
    apply Execution.more _ ih
    rfl

theorem chain (xs : Execution m a b) (ys : Execution m b c) : Execution m a c := by
  induction xs with
  | stop => exact ys
  | more h _ ih => exact .more h (ih ys)

/-- Every accepted request on the original-source certificate enters its own
verified function graph. The actual evaluator binds the arguments and reaches
the checked body after finitely many host charge and dispatch transitions. -/
theorem prepared_entry (cert : Risp.Core.Graph.CheckedModule)
    (request : initial cert.source.image label inputs = .ok s) :
    ∃ u f ctx roots tail graph,
      Execution cert.source.image s u ∧ Accounted u ∧ RootsOK u ∧
      u.work = .charge (.eval ctx f.body) :: .leave roots :: tail ∧
      Risp.Core.Typed cert.source.image.program f.sig.vars (Risp.Core.formals f.sig.params)
        f.body (.value f.sig.result) ∧
      Risp.Core.Graph.verify cert.source.image.program f = .ok graph := by
  let module_ := cert.source.image
  have entryOK := initial_safe request
  simp only [initial] at request
  split at request
  next ground actuals ha =>
    simp only [pure,Except.pure,Except.ok.injEq] at request
    subst s
    obtain ⟨signature,_,argsOK⟩ := Risp.Host.request_parts ha
    obtain ⟨f,found,arity,types⟩ := resolved_target signature
    have inDefs := List.mem_of_find?_eq_some found
    obtain ⟨graph,checked⟩ := Risp.Core.Graph.every_body_verified cert f inDefs
    obtain ⟨arityInput,actualCount⟩ := input_lengths argsOK
    let backing := actuals.map hostBacking
    let values := actuals.map hostOperand
    let exits := [Task.leave (actuals.reverse.map (·.root))]
    let mid : State := {
      store := backing, nextRoot := actuals.length, nextToken := Risp.Host.width inputs,
      operands := values.reverse, work := .dispatch (some label) values.length :: exits}
    have n : values.length = inputs.length := by simp [values,actualCount]
    have entryPath : Execution module_
        {mid with work := inputs.map (fun _ => .charge .hostActual) ++ mid.work} mid :=
      thread_actuals module_ mid inputs mid.work
    have noDeferred : (inputs.map (fun _ => Task.charge .hostActual)).flatMap deferred = [] := by
      induction inputs with
      | nil => rfl
      | cons _ _ ih => simp [deferred]
    have midAccount : Accounted mid := by
      intro t
      have ok := entryOK.2 t
      simpa [mid,currentAccount,backing,values,exits,n,List.map_reverse,List.flatMap_append,
        noDeferred,deferred] using ok
    have sourceKeys : backing.map Prod.fst = List.range' 0 inputs.length := entryOK.1
    have midRoots : RootsOK mid := by
      constructor
      · change (backing.map Prod.fst).Nodup
        rw [sourceKeys]
        exact List.nodup_range' 1
      · intro r inside
        change r ∈ backing.map Prod.fst at inside
        rw [sourceKeys,List.mem_range'_1] at inside
        simpa [mid,actualCount] using inside.2
    obtain ⟨u,step,account,roots,_,_,_,ctx,scope,scheduled,_⟩ :=
      machine_call_safe midAccount midRoots found (arity.trans (arityInput.trans n.symm)) types
        (.inl (show mid.work = _ ∧ mid.operands = values.reverse ++ [] from ⟨rfl,by simp [mid]⟩))
    refine ⟨u,f,ctx,scope,exits,graph,?_,account,roots,scheduled,
      Risp.Core.validated_module _ cert.source.valid f inDefs,checked⟩
    have finalStep : Execution module_ mid u :=
      .more (by simp [module_,Risp.Machine.step,StateT.run,step,bind,Except.bind,pure,Except.pure]) .stop
    have path := chain entryPath finalStep
    simpa [mid,backing,values,exits,actualCount,List.map_reverse,module_] using path
  next => contradiction

#print axioms formal_bindings
#print axioms machine_call_safe
#print axioms prepared_entry
end Risp.Machine
