import SoundStore
import GenericCalls

/-! A call uses the instantiated label from the enclosing generic environment.
At the value level a shared argument carries a read-only snapshot. Callee
locals are discarded at return. The recursion bound is supplied by the caller
of `dispatch`, so the induction step also handles mutually recursive bodies. -/
namespace Risp.Core.Sound

open Risp.CallMachine (Label Value)
open Risp.Machine.Primitives (Values)
open Generics (RespectsCopy bindings mapSignature)

abbrev Dispatch := Label → List Value → Result Value

def CallsOK (m : Module) (call : Dispatch) : Prop :=
  ∀ (label : Label) (sig : Sig) (vs : List Value),
    label.signature m.program.globals = some sig →
    Values m.program.globals vs (sig.params.map Formal.ty) →
    Safe (fun v => CallMachine.Typed m.program.globals v sig.result) (call label vs)

/-- Inputs are in source order, with the same lookup order as `formals`. -/
def enter : List Formal → List Value → Store
  | p::ps, v::vs =>
    let rest := enter ps vs
    match p.mode with
    | .shared => snapshot rest p.id v
    | .owned | .mutOwner => bind rest p.id v
  | _, _ => empty

theorem enter_ok {ps : List Formal} {sub : Subst}
    (typed : Values g vs (ps.map fun p => p.ty.subst sub)) :
    Fits g sub (formals ps) (enter ps vs) := by
  induction ps generalizing vs with
  | nil => cases typed; exact empty_ok
  | cons p ps ih =>
    cases typed with
    | cons val vals =>
      simp only [formals,List.map_cons,enter]
      cases p.mode with
      | owned => exact bind_ok _ false (ih vals) val
      | mutOwner => exact bind_ok _ true (ih vals) val
      | shared => exact snapshot_ok _ (ih vals) val

private theorem resolved {m : Module} {s si : Sig}
    (valid : m.valid = true) (copy : RespectsCopy bs sub)
    (found : m.program.globals n = some s) (inst : s.instantiate bs ts = some si) :
    (Label.mk n (ts.map (Ty.subst sub))).signature m.program.globals =
      some (mapSignature sub si) := by
  simp only [Label.signature,found]
  refine Generics.nested_instantiation ?_ copy inst
  simp only [Module.program,Option.map_eq_some_iff] at found
  obtain ⟨d,lookup,rfl⟩ := found
  simp only [Module.valid,Bool.and_eq_true,List.all_eq_true] at valid
  exact (valid.2 d (List.mem_of_find?_eq_some lookup)).1.1

theorem direct_ok {m : Module} {s si : Sig}
    (valid : m.valid = true) (calls : CallsOK m call) (copy : RespectsCopy bs sub)
    (found : m.program.globals n = some s) (inst : s.instantiate bs ts = some si)
    (args : Values m.program.globals vs (si.params.map fun p => p.ty.subst sub)) :
    Safe (fun v => CallMachine.Typed m.program.globals v (si.result.subst sub))
      (call ⟨n,ts.map (Ty.subst sub)⟩ vs) := by
  apply calls _ _ _ (resolved valid copy found inst)
  simpa only [mapSignature,List.map_map,Function.comp_def] using args

private theorem subst_fn (sub : Subst) (ts : List Ty) (r : Ty) :
    (Ty.fn ts r).subst sub = Ty.fn (ts.map (Ty.subst sub)) (r.subst sub) := by
  simp only [Ty.fn,Ty.subst,Ty.function.injEq,and_true]
  induction ts <;> simp_all [TyList.subst]

theorem pointer_ok {m : Module} {s si : Sig}
    (valid : m.valid = true) (copy : RespectsCopy bs sub)
    (found : m.program.globals n = some s) (inst : s.instantiate bs ts = some si)
    (owned : ∀ p ∈ si.params, p.mode ≠ .shared) :
    CallMachine.Typed m.program.globals (.function ⟨n,ts.map (Ty.subst sub)⟩)
      ((Ty.fn (si.params.map Formal.ty) si.result).subst sub) := by
  have modes : ∀ p ∈ (mapSignature sub si).params, p.mode ≠ .shared := by
    intro p mem
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp mem
    exact owned q hq
  simpa only [subst_fn,mapSignature,List.map_map,Function.comp_def] using
    CallMachine.Typed.function (resolved valid copy found inst) modes

def invoke (call : Dispatch) : List Value → Result Value
  | .function key :: vs => call key vs
  | _ => .fault

private theorem unpack (ts : List Ty) : (ts.foldr TyList.cons .nil).toList = ts := by
  induction ts <;> simp_all [TyList.toList]

theorem invoke_ok {m : Module} {sub : Subst} {ts : List Ty} {r : Ty}
    (calls : CallsOK m call)
    (args : Values m.program.globals vs (((Ty.fn ts r)::ts).map (Ty.subst sub))) :
    Safe (fun v => CallMachine.Typed m.program.globals v (r.subst sub)) (invoke call vs) := by
  simp only [List.map_cons,subst_fn] at args
  cases args with
  | cons fn rest =>
    generalize eq : Ty.fn _ _ = ty at fn
    cases fn <;> simp only [Ty.fn] at eq <;> try contradiction
    case function keyOK modes =>
      injection eq with ins out
      have inputs := congrArg TyList.toList ins
      simp only [unpack] at inputs
      rw [out]
      exact calls _ _ _ keyOK (inputs ▸ rest)

def dispatch (m : Module) (body : Subst → Store → Term → Result Value) : Dispatch :=
  fun label vs =>
    match m.defs.find? (fun d => d.label == label.name) with
    | none => .fault
    | some d => body (bindings d.sig.vars label.args) (enter d.sig.params vs) d.body

private theorem inst_eq {s target : Sig} (inst : s.instantiate [] ts = some target) :
    target = mapSignature (bindings s.vars ts) s := by
  unfold Sig.instantiate at inst
  simp only [guard,Bind.bind,Option.bind,Pure.pure] at inst
  split at inst <;> try contradiction
  split at inst <;> try contradiction
  exact (Option.some.inj inst).symm

theorem dispatch_ok {m : Module} {body : Subst → Store → Term → Result Value}
    (bodies : ∀ d ∈ m.defs, ∀ sub st, RespectsCopy d.sig.vars sub →
      Fits m.program.globals sub (formals d.sig.params) st →
      Safe (fun v => CallMachine.Typed m.program.globals v (d.sig.result.subst sub))
        (body sub st d.body)) :
    CallsOK m (dispatch m body) := by
  intro label sig vs hasSig args
  unfold dispatch
  cases lookup : m.defs.find? (fun d => d.label == label.name) with
  | none => simp [Label.signature,Module.program,lookup] at hasSig
  | some d =>
    simp only [Label.signature,Module.program,lookup,Option.map_some,Bind.bind,Option.bind] at hasSig
    rw [inst_eq hasSig] at args ⊢
    refine bodies d (List.mem_of_find?_eq_some lookup) _ _
      (Generics.accepted_environment hasSig) (enter_ok ?_)
    simpa only [mapSignature,List.map_map,Function.comp_def] using args

#print axioms enter_ok
#print axioms direct_ok
#print axioms pointer_ok
#print axioms invoke_ok
#print axioms dispatch_ok
end Risp.Core.Sound
