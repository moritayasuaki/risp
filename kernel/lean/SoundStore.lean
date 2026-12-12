import SoundBase

/-! The ordinary core's value semantics uses a stack of lexical bindings.
A local borrow points into the suffix in which its place was resolved.
This makes writes visible through the owner immediately, even if an inner
binding shadows an outer name. Reads of shared call inputs and borrowed
datum children use immutable snapshots. Move availability and loan conflicts
are checked by the separate ownership graph. -/
namespace Risp.Core.Sound
open Risp.CallMachine (Value)

inductive Cell where
  | owner (value : Value)
  | saved (value : Value)
  | ref (unique : Bool) (target : Path)
  deriving Repr

abbrev Store := List (Nat × Cell)

def empty : Store := []
def bind (s : Store) (i : Nat) (v : Value) : Store := (i,.owner v) :: s
def snapshot (s : Store) (i : Nat) (v : Value) : Store := (i,.saved v) :: s
def borrow (s : Store) (i : Nat) (u : Bool) (p : Path) : Store := (i,.ref u p) :: s
def pop (s : Store) : Store := s.tail

/-- A reference's target is checked in the original, outer environment. -/
inductive CellFits (g : Globals) (sub : Subst) (e : Env) : Cell → Slot → Prop where
  | owner : CallMachine.Typed g v (t.subst sub) → CellFits g sub e (.owner v) (.owner t m)
  | saved : CallMachine.Typed g v (t.subst sub) → CellFits g sub e (.saved v) (.handle t false)
  | ref : place e p = some (t,m) → (u = true → m = true) →
      CellFits g sub e (.ref u p) (.handle t u)

inductive Fits (g : Globals) (sub : Subst) : Env → Store → Prop where
  | nil : Fits g sub [] []
  | cons : CellFits g sub e c slot → Fits g sub e s →
      Fits g sub ((i,slot)::e) ((i,c)::s)

theorem empty_ok : Fits g sub [] empty := .nil

theorem bind_ok (i : Nat) (m : Bool) (fit : Fits g sub e s)
    (val : CallMachine.Typed g v (t.subst sub)) :
    Fits g sub ((i,.owner t m)::e) (bind s i v) :=
  .cons (.owner val) fit

theorem snapshot_ok (i : Nat) (fit : Fits g sub e s)
    (val : CallMachine.Typed g v (t.subst sub)) :
    Fits g sub ((i,.handle t false)::e) (snapshot s i v) :=
  .cons (.saved val) fit

theorem borrow_ok (i : Nat) (u : Bool) (fit : Fits g sub e s)
    (loc : place e p = some (t,m)) (w : u = true → m = true) :
    Fits g sub ((i,.handle t u)::e) (borrow s i u p) :=
  .cons (.ref loc w) fit

theorem pop_ok (fit : Fits g sub ((i,slot)::e) s) : Fits g sub e (pop s) := by
  cases fit with | cons _ outer => exact outer

private def field : Value → List Bool → Option Value
  | v, [] => some v
  | .pair a b, k::ks => field (if k then b else a) ks
  | _, _::_ => none

private def updateField (v : Value) : Value → List Bool → Option Value
  | _, [] => some v
  | .pair a b, false::ks => return .pair (← updateField v a ks) b
  | .pair a b, true::ks => return .pair a (← updateField v b ks)
  | _, _::_ => none

private def find (i : Nat) : Store → Option (Cell × Store)
  | [] => none
  | (j,c)::s => if i == j then some (c,s) else find i s

private def change (i : Nat) (f : Cell → Store → Option (Cell × Store)) : Store → Option Store
  | [] => none
  | (j,c)::s => do
    if i == j then
      let (next,rest) ← f c s
      return (j,next)::rest
    else return (j,c)::(← change i f s)

def read (s : Store) (p : Path) : Option Value := do
  let (.owner v,_) ← find p.root s | none
  field v p.fields

theorem read_bind (s : Store) (i j : Nat) (v : Value) :
    read (bind s j v) ⟨i,[]⟩ = if i == j then some v else read s ⟨i,[]⟩ := by
  by_cases same : i = j <;> simp [read,bind,find,field,same]

def write (s : Store) (p : Path) (v : Value) : Option Store :=
  change p.root (fun
    | .owner old,rest => return (.owner (← updateField v old p.fields),rest)
    | _,_ => none) s

def load (s : Store) (i : Nat) : Option Value := do
  match ← find i s with
  | (.saved v,_) => some v
  | (.ref _ p,rest) => read rest p
  | _ => none

def writeRef (s : Store) (i : Nat) (v : Value) : Option Store :=
  change i (fun
    | .ref true p,rest => return (.ref true p,← write rest p v)
    | _,_ => none) s

private theorem place_parts (loc : place e p = some (t,m)) :
    ∃ root, e.lookup p.root = some (.owner root m) ∧ select root p.fields = some t := by
  cases h : e.lookup p.root with
  | none => simp [place,h] at loc
  | some slot =>
    cases slot with
    | handle => simp [place,h] at loc
    | owner a writable =>
      cases sel : select a p.fields with
      | none => simp [place,h,sel] at loc
      | some b =>
        simp [place,h,sel] at loc
        obtain ⟨rfl,rfl⟩ := loc
        exact ⟨a,rfl,sel⟩

theorem place_root {e : Env} (owner : e.lookup i = some (.owner t m)) :
    place e ⟨i,[]⟩ = some (t,m) := by
  simp [place,owner,select]

private theorem select_append (first : select t fs = some a) (last : select a rest = some b) :
    select t (fs ++ rest) = some b := by
  induction fs generalizing t with
  | nil =>
    simp [select] at first
    exact first ▸ last
  | cons k ks ih =>
    cases t <;> simp [select] at first ⊢
    exact ih first

theorem place_view {v : ViewSig} (loc : place e p = some (v.input,m)) (ok : v.valid = true) :
    place e {p with fields := p.fields ++ v.projection} = some (v.output,m) := by
  simp only [ViewSig.valid,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨_,owner,sel⟩ := place_parts loc
  simp [place,owner,select_append sel ok.2]

private theorem find_ok (fit : Fits g sub e s) (found : e.lookup i = some slot) :
    ∃ c rest env, find i s = some (c,rest) ∧ CellFits g sub env c slot ∧ Fits g sub env rest := by
  induction fit with
  | nil => simp at found
  | @cons env c ty store j val outer ih =>
    by_cases h : i = j
    · subst j
      simp at found
      subst slot
      exact ⟨c,store,env,by simp [find],val,outer⟩
    · have miss := beq_eq_false_iff_ne.mpr h
      simp only [List.lookup_cons,miss] at found
      simpa [find,miss] using ih found

private theorem change_ok (fit : Fits g sub e s) (found : e.lookup i = some slot)
    {f : Cell → Store → Option (Cell × Store)}
    (pres : ∀ {c rest env}, CellFits g sub env c slot → Fits g sub env rest →
      ∃ next tail, f c rest = some (next,tail) ∧ CellFits g sub env next slot ∧ Fits g sub env tail) :
    ∃ s', change i f s = some s' ∧ Fits g sub e s' := by
  induction fit with
  | nil => simp at found
  | @cons env c ty store j val outer ih =>
    by_cases h : i = j
    · subst j
      simp at found
      subst slot
      obtain ⟨next,tail,updated,fitsNext,fitsTail⟩ := pres val outer
      exact ⟨_,by simp [change,updated],.cons fitsNext fitsTail⟩
    · have miss := beq_eq_false_iff_ne.mpr h
      simp only [List.lookup_cons,miss] at found
      obtain ⟨tail,updated,fitsTail⟩ := ih found
      exact ⟨_,by simp [change,miss,updated],.cons val fitsTail⟩

/-- Projection is guided by the generic type, even when a type variable
is instantiated with a pair. The new value must have the substituted
field type. -/
private theorem field_ok {a : Ty} (typed : CallMachine.Typed g v (a.subst sub))
    (sel : select a fs = some t) :
    (∃ x, field v fs = some x ∧ CallMachine.Typed g x (t.subst sub)) ∧
    (∀ x, CallMachine.Typed g x (t.subst sub) →
      ∃ y, updateField x v fs = some y ∧ CallMachine.Typed g y (a.subst sub)) := by
  induction fs generalizing a v with
  | nil =>
    simp [select] at sel
    subst t
    exact ⟨⟨_,rfl,typed⟩, fun x ok => ⟨x,by simp [updateField],ok⟩⟩
  | cons k ks ih =>
    cases a <;> simp only [select] at sel
    all_goals try contradiction
    simp only [Ty.subst] at typed ⊢
    cases typed with
    | pair left right =>
      cases k
      · obtain ⟨get,put⟩ := ih left sel
        refine ⟨get,fun x ok => ?_⟩
        obtain ⟨_,updated,inner⟩ := put x ok
        exact ⟨_,by simp [updateField,updated],.pair inner right⟩
      · obtain ⟨get,put⟩ := ih right sel
        refine ⟨get,fun x ok => ?_⟩
        obtain ⟨_,updated,inner⟩ := put x ok
        exact ⟨_,by simp [updateField,updated],.pair left inner⟩

theorem read_ok (fit : Fits g sub e s) (loc : place e p = some (t,m)) :
    ∃ v, read s p = some v ∧ CallMachine.Typed g v (t.subst sub) := by
  obtain ⟨_,owner,sel⟩ := place_parts loc
  obtain ⟨_,_,_,found,cell,_⟩ := find_ok fit owner
  cases cell with
  | owner typed => simpa [read,found] using (field_ok typed sel).1

theorem write_ok (fit : Fits g sub e s) (loc : place e p = some (t,true))
    (val : CallMachine.Typed g v (t.subst sub)) :
    ∃ s', write s p v = some s' ∧ Fits g sub e s' := by
  obtain ⟨_,owner,sel⟩ := place_parts loc
  apply change_ok fit owner
  intro c rest env cell outer
  cases cell with
  | owner typed =>
    obtain ⟨_,updated,inner⟩ := (field_ok typed sel).2 v val
    exact ⟨_,_,by simp [updated],.owner inner,outer⟩

theorem load_ok (fit : Fits g sub e s) (loc : e.lookup i = some (.handle t m)) :
    ∃ v, load s i = some v ∧ CallMachine.Typed g v (t.subst sub) := by
  obtain ⟨_,_,_,found,cell,outer⟩ := find_ok fit loc
  cases cell with
  | saved typed => exact ⟨_,by simp [load,found],typed⟩
  | ref target _ => simpa [load,found] using read_ok outer target

theorem writeRef_ok (fit : Fits g sub e s) (loc : e.lookup i = some (.handle t true))
    (val : CallMachine.Typed g v (t.subst sub)) :
    ∃ s', writeRef s i v = some s' ∧ Fits g sub e s' := by
  apply change_ok fit loc
  intro c rest env cell outer
  cases cell with
  | ref target writable =>
    obtain rfl := writable rfl
    obtain ⟨_,updated,inner⟩ := write_ok outer target val
    exact ⟨_,_,by simp [updated],.ref target id,inner⟩

private theorem field_after_update (updated : updateField v old fs = some next) :
    field next fs = some v := by
  induction fs generalizing old next with
  | nil =>
    simp [updateField] at updated
    subst next
    rfl
  | cons k ks ih =>
    cases old <;> cases k <;> simp [updateField,Option.bind_eq_some_iff] at updated
    all_goals
      obtain ⟨_,inner,rfl⟩ := updated
      exact ih inner

private theorem find_after_change (updated : change i f s = some s') :
    ∃ c rest next tail, f c rest = some (next,tail) ∧ find i s' = some (next,tail) := by
  induction s generalizing s' with
  | nil => simp [change] at updated
  | cons item store ih =>
    rcases item with ⟨j,c⟩
    by_cases h : i = j
    · subst j
      cases here : f c store with
      | none => simp [change,here] at updated
      | some pair =>
        rcases pair with ⟨next,tail⟩
        simp [change,here] at updated
        subst s'
        exact ⟨_,_,_,_,here,by simp [find]⟩
    · have miss := beq_eq_false_iff_ne.mpr h
      simp [change,miss,Option.bind_eq_some_iff] at updated
      obtain ⟨_,inner,rfl⟩ := updated
      simpa [find,miss] using ih inner

/-- Successful stores replace the selected value, even without a typing
assumption. The progress lemmas above guarantee success for well-typed inputs. -/
theorem read_after_write (updated : write s p v = some s') : read s' p = some v := by
  obtain ⟨c,_,_,_,inner,found⟩ := find_after_change updated
  cases c <;> simp [Option.bind_eq_some_iff] at inner
  obtain ⟨_,changed,rfl,rfl⟩ := inner
  simpa [read,found] using field_after_update changed

theorem load_after_writeRef (updated : writeRef s i v = some s') : load s' i = some v := by
  obtain ⟨c,_,_,_,inner,found⟩ := find_after_change updated
  cases c with
  | ref u p =>
    cases u <;> simp [Option.bind_eq_some_iff] at inner
    obtain ⟨changed,rfl⟩ := inner
    simpa [load,found] using read_after_write changed
  | _ => contradiction

/-- The reference updates its lexical owner. Leaving scope only discards
the reference itself. -/
theorem owner_after_writeRef (updated : writeRef (borrow s i true p) i v = some s') :
    read (pop s') p = some v := by
  cases changed : write s p v with
  | none => simp [borrow,writeRef,change,changed] at updated
  | some rest =>
    simp [borrow,writeRef,change,changed] at updated
    subst s'
    exact read_after_write changed

-- A shadowing inner owner cannot redirect an existing reference.
example :
    let p : Path := ⟨0,[true,false]⟩
    let s := bind empty 0 (.pair .unit (.pair (.word 2) (.boolean true)))
    let inner := bind (borrow s 1 true p) 0 (.word 3)
    (do
      let s' ← writeRef inner 1 (.word 4)
      return (← read s' ⟨0,[]⟩, ← read (pop (pop s')) ⟨0,[]⟩)) =
      some (.word 3, .pair .unit (.pair (.word 4) (.boolean true))) := by
  rfl

end Risp.Core.Sound

#print axioms Risp.Core.Sound.place_view
#print axioms Risp.Core.Sound.read_ok
#print axioms Risp.Core.Sound.write_ok
#print axioms Risp.Core.Sound.load_ok
#print axioms Risp.Core.Sound.writeRef_ok
#print axioms Risp.Core.Sound.load_after_writeRef
#print axioms Risp.Core.Sound.owner_after_writeRef
