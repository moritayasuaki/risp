import ControlSafety
import GenericCalls

namespace Risp.Machine.Formals
open Risp.Core (Module Formal Ty Env Subst Sig Definition)
open Risp.CallMachine (Label Value Typed)
open Risp.OwnedStore (Cell pack Shaped)
open Risp.Machine.Control (Holds)

/-- Actuals in source order. A descriptor witnesses a fully readable, typed value in
    the *caller* store. Distinct shared arguments may give the same address. -/
inductive Supplies (m : Module) (s : State) (sub : Subst) : Formal → Operand → Prop where
  | owned (mode : p.mode ≠ .shared) (typed : Typed m.program.globals v (p.ty.subst sub)) :
      Supplies m s sub p (.value v)
  | shared (mode : p.mode = .shared) (read : observed s.store a = some v)
      (typed : Typed m.program.globals v (p.ty.subst sub)) : Supplies m s sub p (.shared a)

inductive Args (m : Module) (s : State) (sub : Subst) : List Formal → List Operand → Prop where
  | nil : Args m s sub [] []
  | cons : Supplies m s sub p o → Args m s sub ps os → Args m s sub (p::ps) (o::os)

theorem Args.length_eq (h : Args m s sub ps os) : ps.length = os.length := by
  induction h <;> simp_all

private theorem member_of_lookup {k : Nat} {ls : List (Nat × α)} (entry : ls.lookup k = some v) : (k,v) ∈ ls := by
  obtain ⟨_,_,rfl,_⟩ := List.lookup_eq_some_iff.mp entry
  simp

theorem lookup_of_unique_mem {k : Nat} {ls : List (Nat × α)}
    (unique : (ls.map Prod.fst).Nodup) (entry : (k,v) ∈ ls) : ls.lookup k = some v := by
  induction ls with
  | nil => contradiction
  | cons p ls ih =>
    obtain ⟨j,w⟩ := p
    simp only [List.map_cons,List.nodup_cons] at unique
    obtain ⟨miss,rest⟩ := unique
    rcases List.mem_cons.mp entry with eq | inside
    · cases eq; simp
    · have ne : j ≠ k := fun h => miss (h ▸ List.mem_map_of_mem inside)
      simp [List.lookup_cons,beq_eq_false_iff_ne.mpr (Ne.symm ne),ih rest inside]

/-- No reversal or zip can change which operand supplies a lexical binder. Both
    the bound location and, for owned operands, the exact packed caller value are observed. -/
theorem bound_lookup (rootOK : RootsOK s) (xs : List (Nat × Operand)) (unique : (xs.map Prod.fst).Nodup)
    (entry : (j,o) ∈ xs) : let block := formalBlock s.nextRoot xs
    match o with
    | .shared a => block.locals.reverse.lookup j = some (.handle a false)
    | .value v => ∃ r, block.locals.reverse.lookup j = some (.owner r) ∧
        (boundState s xs).store.lookup r = some (pack v) := by
  have localKeys : ((formalBlock s.nextRoot xs).locals.reverse.map Prod.fst).Nodup := by
    rw [List.map_reverse,(formal_keys s.nextRoot xs).2.2]
    exact (List.reverse_perm _).symm.nodup unique
  have moved := formal_bindings s.nextRoot xs entry
  cases o with
  | shared a => exact lookup_of_unique_mem localKeys (List.mem_reverse.mpr moved)
  | value v =>
    obtain ⟨r,boundHere,stored⟩ := moved
    exact ⟨r,lookup_of_unique_mem localKeys (List.mem_reverse.mpr boundHere),
      lookup_of_unique_mem (bound_roots rootOK xs).1.1 (List.mem_append_left _ (List.mem_reverse.mpr stored))⟩

private theorem member_actual (argsOK : Args m s sub ps args) (member : p ∈ ps) :
    ∃ o, (p.id,o) ∈ (ps.map Formal.id).zip args ∧ Supplies m s sub p o := by
  induction argsOK with
  | nil => contradiction
  | cons h _ ih =>
    rcases List.mem_cons.mp member with rfl | later
    · exact ⟨_,List.mem_cons_self,h⟩
    · obtain ⟨o,mem,ty⟩ := ih later; exact ⟨o,List.mem_cons_of_mem _ mem,ty⟩

def substitution (f : Definition) (label : Label) : Subst := (f.sig.vars.map Prod.fst).zip label.args

def context (s : State) (f : Definition) (label : Label) (args : List Operand) : Context :=
  ⟨(formalBlock s.nextRoot ((f.sig.params.map Formal.id).zip args)).locals.reverse,substitution f label,s.nextActivation⟩

private theorem lookup_below (rootOK : RootsOK s) (present : (s.store.lookup r).isSome) : r < s.nextRoot := by
  obtain ⟨p,mem,eq⟩ := List.lookup_isSome_iff.mp present
  exact rootOK.2 r (List.mem_map.mpr ⟨p,mem,(beq_iff_eq.mp eq).symm⟩)

theorem in_store (rootOK : RootsOK s) (read : observed s.store a = some v) : a.root < s.nextRoot := by
  cases h : s.store.lookup a.root with
  | none => simp [observed,h] at read
  | some c => exact lookup_below rootOK (by rw [h]; rfl)

/-- Formal modes and types from an ordinary definition describe the actual runtime
    environment in its new activation, for any mix of ground instantiations and modes. -/
theorem formal_environment (m : Module) (s : State) (f : Definition) (label : Label) (args : List Operand)
    (vs : List Operand) (rest : List Task) (rootOK : RootsOK s) (uniques : (f.sig.params.map Formal.id).Nodup)
    (types : Args m s (substitution f label) f.sig.params args) :
    Holds m (calleeState s f label args vs rest) (context s f label args) (Risp.Core.formals f.sig.params) := by
  let xs := (f.sig.params.map Formal.id).zip args
  have distinct : (xs.map Prod.fst).Nodup := by
    dsimp only [xs]
    rw [List.map_fst_zip (by simp only [List.length_map,types.length_eq]; exact Nat.le_refl _)]
    exact uniques
  intro j kind found
  obtain ⟨p,mem,e⟩ := List.mem_map.mp (member_of_lookup found)
  obtain ⟨o,inside,typed⟩ := member_actual types mem
  have binding := bound_lookup rootOK xs distinct inside
  cases typed with
  | owned mode ok =>
    obtain ⟨r,loc,stored⟩ := binding
    cases hm : p.mode <;> simp [hm] at mode e
    all_goals obtain ⟨rfl,rfl⟩ := e; exact ⟨r,_,loc,stored,Risp.OwnedStore.pack_shaped ok⟩
  | shared mode read ok =>
    simp [mode] at e
    obtain ⟨rfl,rfl⟩ := e
    have low := in_store rootOK read
    have bound := (formal_keys s.nextRoot xs).2.1
    refine ⟨_,binding,?_⟩
    change _ < (formalBlock s.nextRoot xs).next
    rw [bound]; omega

private theorem decoded_arguments (m : Module) (s : State) (sub : Subst) (fs : List Formal)
    (decoded : Risp.Host.decodeArgs root token (fs.map (fun p => {p with ty := p.ty.subst sub})) inputs = some rows)
    (placed : ∀ a ∈ rows, s.store.lookup a.root = some (hostBacking a).2) :
    Args m s sub fs (rows.map hostOperand) := by
  induction fs generalizing root token inputs rows with
  | nil =>
    cases inputs <;> simp [Risp.Host.decodeArgs] at decoded
    subst rows; exact .nil
  | cons f fs ih =>
    cases inputs with
    | nil => contradiction
    | cons x xs =>
      by_cases good : x.valid = true ∧ f.ty.subst sub = x.type
      · cases rest : Risp.Host.decodeArgs (root+1) (token+x.size) (fs.map (fun p => {p with ty := p.ty.subst sub})) xs with
        | none => simp [Risp.Host.decodeArgs,guard,good,rest] at decoded
        | some tail =>
          simp [Risp.Host.decodeArgs,guard,good,rest] at decoded
          subst rows
          apply Args.cons _ (ih rest fun a mem => placed a (List.mem_cons_of_mem _ mem))
          have typed : Typed m.program.globals (Risp.Host.materialize token x) (f.ty.subst sub) :=
            good.2 ▸ Risp.Host.input_typed x token good.1
          by_cases shared : f.mode = .shared
          · have back := placed (Risp.Host.pass root token f.mode x) List.mem_cons_self
            have stored : s.store.lookup root = some (pack (Risp.Host.materialize token x)) := by
              simpa [hostBacking,Risp.Host.pass,shared] using back
            simp only [hostOperand,Risp.Host.pass,shared,if_true]
            exact .shared shared (by simp [observed,stored,Risp.OwnedStore.atPath,Risp.OwnedStore.unpack_pack]) typed
          · simpa [hostOperand,Risp.Host.pass,shared] using Supplies.owned (m := m) (s := s) shared typed
      · simp [Risp.Host.decodeArgs,guard,good,failure] at decoded

theorem zip_subst (vars : Risp.Core.Bounds) (args : List Ty) :
    (vars.map Prod.fst).zip args = Risp.Core.Generics.bindings vars args := by
  induction vars generalizing args with
  | nil => rfl
  | cons v vs ih => cases args <;> simp [Risp.Core.Generics.bindings] at ih ⊢; exact ih _

private theorem instantiation {f : Definition} {label : Label} {sig : Sig} (h : f.sig.instantiate [] label.args = some sig) :
    f.sig.vars.length = label.args.length ∧ sig.params = f.sig.params.map (fun p => {p with ty := p.ty.subst (substitution f label)}) := by
  unfold Risp.Core.Sig.instantiate at h
  simp only [guard] at h
  split at h <;> try contradiction
  rename_i len
  split at h <;> try contradiction
  cases h
  exact ⟨by simpa using len,by simp [substitution,zip_subst,Risp.Core.Generics.bindings]⟩

private theorem locate_callee {m : Module} {label : Label} (signature : label.signature m.program.globals = some sig) :
    ∃ f, m.defs.find? (·.label == label.name) = some f ∧ f.sig.instantiate [] label.args = some sig := by
  cases found : m.defs.find? (·.label == label.name) with
  | none => simp [Risp.CallMachine.Label.signature,Risp.Core.Module.program,found] at signature
  | some f => exact ⟨f,rfl,by simpa [Risp.CallMachine.Label.signature,Risp.Core.Module.program,found] using signature⟩

/-- Extending the caller with a fresh formal block preserves the observed
    payload of every readable caller address, including interior datum selectors. -/
theorem keeps_referent (rootOK : RootsOK s) (f : Definition) (label : Label) (args vs : List Operand)
    (rest : List Task) (observes : observed s.store a = some v) :
    observed (calleeState s f label args vs rest).store a = some v := by
  have same := (callee_roots rootOK f label args vs rest).2 a.root (in_store rootOK observes)
  simpa only [observed,same] using observes

/-- Direct and indirect dispatch share the same all-mode transfer. The post-state
    is the exact runtime calleeState, including its physical context and store. -/
theorem activate (cert : Risp.Core.Graph.CheckedModule) (wf : Prefix.WellFormed s)
    (label : Label) (f : Definition) (found : cert.source.image.defs.find? (·.label == label.name) = some f)
    (generics : f.sig.vars.length = label.args.length)
    (types : Args cert.source.image s (substitution f label) f.sig.params args)
    (call : (s.work = .dispatch (some label) args.length :: tail ∧ s.operands = args.reverse ++ vs) ∨
      (s.work = .dispatch none args.length :: tail ∧ s.operands = args.reverse ++ .value (.function label) :: vs)) :
    let u := calleeState s f label args vs tail
    transition cert.source.image s = .ok u ∧ Prefix.WellFormed u ∧ Prefix.PinnedStep s u ∧
      Holds cert.source.image u (context s f label args) (Risp.Core.formals f.sig.params) := by
  let m := cert.source.image
  let post := calleeState s f label args vs tail
  have step : transition m s = .ok post := by
    rcases call with ⟨w,stack⟩ | ⟨w,stack⟩
    · exact dispatch_direct w stack found types.length_eq generics
    · exact dispatch_indirect w stack found types.length_eq generics
  obtain ⟨u,e,account,roots,stack,_,_,_⟩ := machine_call_safe wf.1 wf.2.1 found types.length_eq generics call
  have same : u = post := Except.ok.inj (e.symm.trans step)
  subst u
  have frozen : Prefix.PinnedStep s post := by
    intro a pin
    obtain ⟨v,read⟩ := Option.isSome_iff_exists.mp (wf.2.2 a pin)
    exact read.trans (keeps_referent wf.2.1 f label args vs tail read).symm
  have surviving : ∀ a ∈ Prefix.pins post, a ∈ Prefix.pins s := by
    intro a mem
    rcases call with ⟨_,ops⟩ | ⟨_,ops⟩
    all_goals simp only [Prefix.pins,stack] at mem; simp [Prefix.pins,ops,List.filterMap_append,mem]
  have unique := Risp.Core.validated_binders _ cert.source.valid f (List.mem_of_find?_eq_some found)
  have names := (List.nodup_append.mp unique).1
  refine ⟨step,⟨account,roots,?_⟩,frozen,formal_environment m s f label args vs tail wf.2.1 names types⟩
  intro a present
  have old := surviving a present
  rw [← frozen a old]
  exact wf.2.2 a old

/-- The host's normal administrative prefix, before the common direct and
    indirect argument-transfer rule. The only pending caller task owns exactly
    the host's physical roots in reverse destruction order. -/
structure HostDispatch (m : Module) (label : Label) (start : State) where
  mid : State
  f : Definition
  args : List Operand
  ground : Sig
  ran : Execution m start mid
  wf : Prefix.WellFormed mid
  found : m.defs.find? (·.label == label.name) = some f
  signature : label.signature m.program.globals = some ground
  instantiated : f.sig.instantiate [] label.args = some ground
  generics : f.sig.vars.length = label.args.length
  types : Args m mid (substitution f label) f.sig.params args
  work : mid.work = [.dispatch (some label) args.length,.leave (mid.store.map Prod.fst).reverse]
  operands : mid.operands = args.reverse

theorem prepared_dispatch (cert : Risp.Core.Graph.CheckedModule) (label : Label) (inputs : List Risp.Host.Input)
    (request : initial cert.source.image label inputs = .ok start) : Nonempty (HostDispatch cert.source.image label start) := by
  let m := cert.source.image
  have initialized := Prefix.initial_wellFormed request
  simp only [initial] at request
  split at request
  next ground rows accepted =>
    simp only [pure,Except.pure,Except.ok.injEq] at request
    subst start
    obtain ⟨signature,_,raw⟩ := Risp.Host.request_parts accepted
    obtain ⟨f,found,inst⟩ := locate_callee signature
    obtain ⟨gen,params⟩ := instantiation inst
    let args := rows.map hostOperand
    let tail := [Task.leave (rows.reverse.map (·.root))]
    let mid : State := {
      store := rows.map hostBacking, nextRoot := rows.length, nextToken := Risp.Host.width inputs,
      operands := args.reverse, work := .dispatch (some label) inputs.length :: tail}
    have ar := (input_lengths raw).2
    have len : args.length = inputs.length := by simpa [args] using ar
    have wf : Prefix.WellFormed mid := by
      refine ⟨?_,initialized.2.1,?_⟩
      · intro token
        have acc := initialized.1 token
        have admin : (inputs.map (fun _ => Task.charge .hostActual)).flatMap deferred = [] := by
          induction inputs with | nil => rfl | cons _ _ ih => simp [deferred]
        simpa [currentAccount,mid,args,tail,List.map_reverse,List.flatMap_append,admin,deferred] using acc
      · simpa [Prefix.pins,mid,args,List.map_reverse] using initialized.2.2
    have typed : Args m mid (substitution f label) f.sig.params args := by
      rw [params] at raw
      apply decoded_arguments m mid (substitution f label) _ raw
      intro row mem
      apply lookup_of_unique_mem wf.2.1.1
      exact List.mem_map_of_mem mem
    have call : mid.work = .dispatch (some label) args.length :: tail ∧ mid.operands = args.reverse ++ [] := by
      simp [mid,len]
    have route := thread_actuals m mid inputs mid.work
    refine ⟨⟨mid,f,args,ground,?_,wf,found,signature,inst,gen,typed,?_,rfl⟩⟩
    · simpa [mid,args,tail,List.map_reverse] using route
    · simpa [mid,tail,hostBacking,List.map_map,Function.comp_def,List.map_reverse] using call.1
  next => contradiction

/-- Every validated portable host request enters its checked definition with typed
    formal owner/handle bindings and a ground Copy-respecting substitution. No
    separate well-formedness, argument typing or alias hypothesis is needed. -/
theorem prepared_formals (cert : Risp.Core.Graph.CheckedModule) (label : Label) (inputs : List Risp.Host.Input)
    (request : initial cert.source.image label inputs = .ok start) :
    ∃ u f ctx scope tail graph, Execution cert.source.image start u ∧ Prefix.WellFormed u ∧
      u.work = .charge (.eval ctx f.body) :: .leave scope :: tail ∧
      Holds cert.source.image u ctx (Risp.Core.formals f.sig.params) ∧
      Risp.Core.Generics.RespectsCopy f.sig.vars ctx.substitution ∧
      Risp.Core.Typed cert.source.image.program f.sig.vars (Risp.Core.formals f.sig.params) f.body (.value f.sig.result) ∧
      Risp.Core.Graph.verify cert.source.image.program f = .ok graph := by
  obtain ⟨d⟩ := prepared_dispatch cert label inputs request
  let tail := [Task.leave (d.mid.store.map Prod.fst).reverse]
  have call : d.mid.work = .dispatch (some label) d.args.length :: tail ∧ d.mid.operands = d.args.reverse ++ [] :=
    ⟨d.work,by simpa using d.operands⟩
  obtain ⟨stepped,safe,_,locals⟩ := activate cert d.wf label d.f d.found d.generics d.types (.inl call)
  have enter : Execution cert.source.image d.mid (calleeState d.mid d.f label d.args [] tail) :=
    .more (by simp [step,StateT.run,stepped,bind,Except.bind,pure,Except.pure]) .stop
  have declared := List.mem_of_find?_eq_some d.found
  obtain ⟨graph,verified⟩ := Risp.Core.Graph.every_body_verified cert d.f declared
  refine ⟨_,d.f,context d.mid d.f label d.args,_,tail,graph,chain d.ran enter,safe,rfl,locals,?_,
    Risp.Core.validated_module _ cert.source.valid d.f declared,verified⟩
  simpa [context,substitution,zip_subst] using Risp.Core.Generics.accepted_environment d.instantiated

#print axioms prepared_dispatch
#print axioms prepared_formals
#print axioms activate
#print axioms keeps_referent
#print axioms bound_lookup
#print axioms formal_environment
end Risp.Machine.Formals
