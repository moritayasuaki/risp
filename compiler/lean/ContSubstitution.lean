import IOFront

/-! Simultaneous type application preserves the distinction between data
and an owned continuation. A parameter's Copy promise also holds after
substitution, including forwarding a variable from an enclosing binder. -/
namespace Risp.IOFront
open Ty

private theorem actualAt (gs : List (String × Bool)) (ts : List Ty)
    (ok : validActuals gs ts = true) (i : Nat) (t : Ty) (atIx : ts[i]? = some t) :
    t.dataType = true ∧ ∀ name, gs[i]? = some (name, true) → t.copyable = true := by
  induction gs generalizing ts i with
  | nil =>
    cases ts <;> simp_all [validActuals]
  | cons g gs ih =>
    cases ts with
    | nil => simp at atIx
    | cons x xs =>
      simp only [validActuals, List.length_cons, beq_iff_eq, Nat.succ.injEq, List.zip_cons_cons,
        List.all_cons, Bool.and_eq_true] at ok
      cases i with
      | zero =>
        simp at atIx
        subst t
        refine ⟨ok.2.1.1, ?_⟩
        intro name eq
        simp at eq
        subst g
        simpa using ok.2.1.2
      | succ i =>
        apply ih xs ?_ i (by simpa using atIx)
        simp [validActuals,ok.1,ok.2.2]

private theorem dataCons {x : Ty} {xs : List Ty} {r : Ty}
    (hx : x.dataType = true) (hxs : validParams xs r = true) :
    validParams (x :: xs) r = true := by
  cases x <;> simp_all [validParams, dataType]

private theorem listOf_data (t : Ty) : (listOf t).dataType = t.dataType := by
  cases t <;> simp [listOf,dataType]

private theorem mapOf_data (t : Ty) : (mapOf t).dataType = t.dataType := by
  cases t <;> simp [mapOf,dataType]

mutual
theorem subst_data {gs : List (String × Bool)} {ts : List Ty}
    (ok : validActuals gs ts = true) (t : Ty) (ht : t.dataType = true) :
    (Ty.subst ts t).dataType = true := by
  cases t with
  | param i c =>
    cases h : ts[i]? with
    | none => simp [Ty.subst,h,dataType]
    | some x => simpa [Ty.subst,h] using (actualAt gs ts ok i x h).1
  | pair a b =>
    simp only [dataType, Bool.and_eq_true] at ht
    simp only [Ty.subst, dataType, Bool.and_eq_true]
    exact ⟨subst_data ok a ht.1, subst_data ok b ht.2⟩
  | fnTy ps r =>
    simp only [dataType, Bool.and_eq_true] at ht
    simp only [Ty.subst, dataType, Bool.and_eq_true]
    exact ⟨subst_data ok r ht.1, subst_params ok ps r ht.2⟩
  | contTy => simp [dataType] at ht
  | listTy t => simpa only [Ty.subst,listOf_data] using subst_data ok t ht
  | mapTy t => simpa only [Ty.subst,mapOf_data] using subst_data ok t ht
  | outcome t => simpa only [Ty.subst,dataType] using subst_data ok t ht
  | word | signed | envMap | words | strings | commands | bytes | boolean | str | unit
  | symbol | datum | float | date | json => simp [Ty.subst,dataType]

theorem subst_params {gs : List (String × Bool)} {ts : List Ty}
    (ok : validActuals gs ts = true) (ps : List Ty) (r : Ty) (hp : validParams ps r = true) :
    validParams (ps.map (Ty.subst ts)) (Ty.subst ts r) = true := by
  cases ps with
  | nil => rfl
  | cons p rest =>
    by_cases token : ∃ a b, p = .contTy a b
    · obtain ⟨a,b,rfl⟩ := token
      simp [validParams] at hp
      obtain ⟨⟨rfl, ha⟩, hb⟩ := hp
      have eq : b = r := (Ty.same_iff b r).mp hb
      subst r
      simp [Ty.subst,validParams,subst_data ok a ha, BEq.beq, Ty.same_iff]
    · have hp' : p.dataType = true ∧ validParams rest r = true := by
        cases p <;> simp_all [validParams, dataType]
      exact dataCons (subst_data ok p hp'.1) (subst_params ok rest r hp'.2)
end

/-- This is the signature returned by the frontend at an explicit call or
function item. Any continuation still occupies the final, answer-matched slot. -/
theorem instantiated_signature {gs : List (String × Bool)} {ps actuals ps' : List Ty} {r r' : Ty}
    (res : r.dataType = true) (formals : validParams ps r = true)
    (checked : instantiateTypes gs ps r actuals = .ok (ps',r')) :
    r'.dataType = true ∧ validParams ps' r' = true := by
  by_cases ok : validActuals gs actuals = true
  · simp [instantiateTypes,ok,pure,Except.pure] at checked
    obtain ⟨rfl,rfl⟩ := checked
    exact ⟨subst_data ok r res, subst_params ok ps r formals⟩
  · simp [instantiateTypes,ok,bind,Except.bind,throw] at checked

/-- All type variable occurrences refer to a declared binder and its actual
bound. Different declarations can use different names for the same index. -/
def Ty.WellScoped (gs : List (String × Bool)) : Ty → Prop
  | .param i copy => ∃ name, gs[i]? = some (name,copy)
  | .pair a b | .contTy a b => a.WellScoped gs ∧ b.WellScoped gs
  | .fnTy ps r => (∀ p ∈ ps, p.WellScoped gs) ∧ r.WellScoped gs
  | .listTy t | .mapTy t | .outcome t => t.WellScoped gs
  | _ => True

theorem subst_copy {gs : List (String × Bool)} {ts : List Ty} (ok : validActuals gs ts = true)
    (t : Ty) (vars : t.WellScoped gs) (copy : t.copyable = true) : (Ty.subst ts t).copyable = true := by
  cases t with
  | param i c =>
    change c = true at copy
    subst c
    simp only [Ty.WellScoped] at vars
    obtain ⟨name,atName⟩ := vars
    cases atIx : ts[i]? with
    | none => simp [Ty.subst,atIx,copyable]
    | some t => simpa [Ty.subst,atIx] using (actualAt gs ts ok i t atIx).2 name atName
  | pair a b =>
    simp only [copyable, Bool.and_eq_true] at copy
    simp only [Ty.subst,copyable,Bool.and_eq_true]
    simp only [Ty.WellScoped] at vars
    exact ⟨subst_copy ok a vars.1 copy.1, subst_copy ok b vars.2 copy.2⟩
  | contTy | bytes | envMap | words | strings | commands | str
  | datum | json | listTy | mapTy | outcome => simp [copyable] at copy
  | fnTy | signed | word | boolean | unit | symbol | float | date => simp [Ty.subst,copyable]

#print axioms instantiated_signature
#print axioms subst_copy
end Risp.IOFront
