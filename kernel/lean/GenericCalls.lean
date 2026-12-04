import CoreCalls

namespace Risp.Core.Generics

def bindings (vars : Bounds) (args : List Ty) : Subst :=
  (vars.zip args).map fun ((n,_),t) => (n,t)

def applyOuter (θ : Subst) (inner : Subst) : Subst :=
  inner.map (fun (n,t) => (n,t.subst θ))

private theorem lookup_outer (θ inner : Subst) (n : String) :
    (applyOuter θ inner).lookup n = (inner.lookup n).map (Ty.subst θ) := by
  induction inner with
  | nil => rfl
  | cons arg rest ih =>
    rcases arg with ⟨name,ty⟩
    by_cases eq : n = name
    · simp [eq,applyOuter]
    · simp [applyOuter,List.lookup_cons,beq_eq_false_iff_ne.mpr eq] at ih ⊢
      exact ih

def Covers (vars : Bounds) (inner : Subst) : Prop :=
  ∀ n, (vars.lookup n).isSome = true → (inner.lookup n).isSome = true

private theorem zip_covers (arity : vars.length = args.length) :
    Covers vars (bindings vars args) := by
  induction vars generalizing args with
  | nil => intro _ h; simp at h
  | cons var vars ih =>
    cases args with
    | nil => simp at arity
    | cons t ts =>
      intro n known
      by_cases eq : n = var.1
      · rcases var with ⟨name,bound⟩
        simp [bindings,eq]
      · rcases var with ⟨name,bound⟩
        have test : (n == name) = false := beq_eq_false_iff_ne.mpr eq
        simp only [List.lookup_cons,test] at known
        simpa [bindings,List.lookup_cons,test] using ih (by simpa using arity) n known

mutual
  theorem subst_twice (θ inner : Subst) (covers : Covers vars inner)
      (t : Ty) (wellScoped : t.scoped vars = true) :
      (t.subst inner).subst θ = t.subst (applyOuter θ inner) := by
    cases t with
    | var n =>
      obtain ⟨a,h⟩ := Option.isSome_iff_exists.mp (covers n wellScoped)
      simp [Ty.subst,lookup_outer,h]
    | pair l r =>
      simp only [Ty.scoped,Bool.and_eq_true] at wellScoped
      obtain ⟨left,right⟩ := wellScoped
      simp only [Ty.subst,subst_twice θ inner covers l left,subst_twice θ inner covers r right]
    | function ins r =>
      simp only [Ty.scoped,Bool.and_eq_true] at wellScoped
      obtain ⟨args,result⟩ := wellScoped
      simp only [Ty.subst,list_subst_twice θ inner covers ins args,subst_twice θ inner covers r result]
    | _ => rfl
  theorem list_subst_twice (θ inner : Subst) (covers : Covers vars inner)
      (ts : TyList) (wellScoped : ts.scoped vars = true) :
      (ts.subst inner).subst θ = ts.subst (applyOuter θ inner) := by
    cases ts with
    | nil => rfl
    | cons t ts =>
      simp only [TyList.scoped,Bool.and_eq_true] at wellScoped
      obtain ⟨first,rest⟩ := wellScoped
      simp only [TyList.subst,subst_twice θ inner covers t first,list_subst_twice θ inner covers ts rest]
end

def mapSignature (θ : Subst) (s : Sig) : Sig :=
  ⟨[],s.params.map (fun p => {p with ty := p.ty.subst θ}),s.result.subst θ⟩

def RespectsCopy (bs : Bounds) (θ : Subst) : Prop :=
  ∀ x, bs.lookup x = some true → Copy [] ((θ.lookup x).getD (.var x))

private theorem map_bindings (θ : Subst) (vs : Bounds) (ts : List Ty) :
    bindings vs (ts.map (Ty.subst θ)) = applyOuter θ (bindings vs ts) := by
  simp [bindings,applyOuter,List.zip_map_right,List.map_map,Function.comp_def,Prod.map]

private theorem map_bounds (outer : RespectsCopy bs θ) (vs : Bounds) (args : List Ty)
    (accepted : (vs.zip args).all (fun ((_,b),t) => !b || t.copyable bs) = true) :
    (vs.zip (args.map (Ty.subst θ))).all (fun ((_,b),t) => !b || t.copyable []) = true := by
  rw [List.zip_map_right,List.all_map,List.all_eq_true]
  intro item mem
  rcases item with ⟨⟨name,requiresCopy⟩,t⟩
  have original := List.all_eq_true.mp accepted _ mem
  cases requiresCopy with
  | false => rfl
  | true =>
    apply (copy_iff [] (t.subst θ)).2
    exact copy_substitution ((copy_iff bs t).1 (by simpa using original)) outer

/-- Instantiating a nested generic call in a checked body and then entering
    the caller's ground environment gives exactly the signature used at dispatch. -/
theorem nested_instantiation {s : Sig} (wellScoped : s.scoped = true) (outer : RespectsCopy bs θ)
    (accepted : s.instantiate bs args = some signature) :
    s.instantiate [] (args.map (Ty.subst θ)) = some (mapSignature θ signature) := by
  unfold Sig.instantiate at accepted ⊢
  simp only [guard,bind,Option.bind,pure,Pure.pure] at accepted
  split at accepted <;> try contradiction
  rename_i arity
  split at accepted <;> try contradiction
  rename_i bounds
  simp only [Option.some.injEq] at accepted
  subst signature
  have len : s.vars.length = args.length := by simpa using arity
  have covered := zip_covers len
  have mapped := map_bounds outer s.vars args (by simpa using bounds)
  simp only [Sig.scoped,Bool.and_eq_true] at wellScoped
  simp only [List.length_map,len,beq_self_eq_true,mapped,guard,if_true,bind,Option.bind,pure,Pure.pure]
  change some (mapSignature (bindings s.vars (args.map (Ty.subst θ))) s) =
    some (mapSignature θ (mapSignature (bindings s.vars args) s))
  rw [map_bindings]
  unfold mapSignature
  simp only [Option.some.injEq,Sig.mk.injEq,true_and,List.map_map,Function.comp_def]
  constructor
  · apply List.map_congr_left
    intro formal inside
    have h := List.all_eq_true.mp wellScoped.1.2 formal inside
    rw [← subst_twice θ _ covered formal.ty h]
  · exact (subst_twice θ _ covered _ wellScoped.2).symm

private theorem zip_respects (vs : Bounds) (args : List Ty)
    (arity : vs.length = args.length)
    (checked : (vs.zip args).all (fun ((_,b),t) => !b || t.copyable []) = true) :
    RespectsCopy vs (bindings vs args) := by
  induction vs generalizing args with
  | nil => intro _ found; contradiction
  | cons binding vs ih =>
    rcases binding with ⟨name,requires⟩
    cases args with
    | nil => simp at arity
    | cons t ts =>
      intro n found
      simp only [List.zip_cons_cons,List.all_cons,Bool.and_eq_true] at checked
      by_cases eq : n = name
      · subst n
        simp at found
        subst requires
        apply (copy_iff [] _).mp
        simpa [bindings] using checked.1
      · have test : (n == name) = false := beq_eq_false_iff_ne.mpr eq
        simp only [List.lookup_cons,test] at found
        have inner := ih ts (by simpa using arity) checked.2 n found
        simpa [bindings,List.lookup_cons,test] using inner

theorem accepted_environment {s : Sig} (accepted : s.instantiate [] args = some target) :
    RespectsCopy s.vars (bindings s.vars args) := by
  unfold Sig.instantiate at accepted
  simp only [guard,bind,Option.bind,pure,Pure.pure] at accepted
  split at accepted <;> try contradiction
  rename_i arity
  split at accepted <;> try contradiction
  rename_i bounds
  exact zip_respects _ _ (by simpa using arity) (by simpa using bounds)

/-- A statically resolved call in a polymorphic function has a valid runtime
    label at every accepted instantiation of its caller. Formal modes, result
    type and payload types all agree with the ground calling interface. -/
theorem ground_dispatch {caller callee : Sig} (context : caller.instantiate [] types = some ground)
    (declared : globals label = some callee) (valid : callee.scoped = true)
    (checked : callee.instantiate caller.vars args = some signature) :
    let sub := bindings caller.vars types
    (Risp.CallMachine.Label.mk label (args.map (Ty.subst sub))).signature globals =
      some (mapSignature sub signature) := by
  simp only [Risp.CallMachine.Label.signature,declared,bind,Option.bind]
  exact nested_instantiation valid (accepted_environment context) checked

#print axioms accepted_environment
#print axioms ground_dispatch
#print axioms nested_instantiation
end Risp.Core.Generics
