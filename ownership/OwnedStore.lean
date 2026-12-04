import StoreSafety
import CoreTyping

namespace Risp.OwnedStore

open Risp.Core (Ty Globals select)
open Risp.CallMachine (Value Typed)
open Risp.Cleanup (Tree count Partition)
open Risp.Stdlib (Datum)

/-- Real owner slots retain holes at moved pair fields. Intermediates and
function results use Value; the hole constructor cannot enter them. -/
inductive Cell where
  | hole | value (v : Value) | pair (l r : Cell)
  deriving Repr

def pack : Value → Cell
  | .pair l r => .pair (pack l) (pack r)
  | v => .value v

def unpack : Cell → Option Value
  | .hole => none
  | .value v => some v
  | .pair l r => return .pair (← unpack l) (← unpack r)

theorem unpack_pack (v : Value) : unpack (pack v) = some v := by
  induction v <;> simp_all [pack,unpack]

def pairTy : Ty → Bool
  | .pair .. => true
  | _ => false

inductive Shaped (globals : Globals) : Cell → Ty → Prop where
  | hole : Shaped globals .hole t
  | value (type : Typed globals v t) (leaf : pairTy t = false) : Shaped globals (.value v) t
  | pair : Shaped globals l a → Shaped globals r b → Shaped globals (.pair l r) (.pair a b)

theorem pack_shaped (typed : Typed g v t) : Shaped g (pack v) t := by
  induction typed with
  | pair _ _ l r => exact .pair l r
  | function sig pure => exact .value (.function sig pure) rfl
  | unit => exact .value .unit rfl
  | boolean => exact .value .boolean rfl
  | word => exact .value .word rfl
  | symbol ok => exact .value (.symbol ok) rfl
  | datum ok => exact .value (.datum ok) rfl

theorem unpack_typed (shape : Shaped g c t) (read : unpack c = some v) : Typed g v t := by
  induction shape generalizing v with
  | hole => simp [unpack] at read
  | value typed _ => cases read; exact typed
  | @pair l a r b _ _ ihl ihr =>
    cases hl : unpack l with
    | none => simp [unpack,hl] at read
    | some vl =>
      cases hr : unpack r with
      | none => simp [unpack,hl,hr] at read
      | some vr =>
        simp [unpack,hl,hr] at read
        cases read
        exact .pair (ihl hl) (ihr hr)

/-- Look up a selected slot itself. A root assignment may inspect a hole. -/
def atPath (cell : Cell) : List Bool → Option Cell
  | [] => some cell
  | side :: rest =>
    match cell with
    | .pair l r => atPath (if side then r else l) rest
    | _ => none

def replace (cell : Cell) (incoming : Cell) : List Bool → Option (Cell × Cell)
  | [] => some (incoming,cell)
  | side :: rest => do
    let .pair l r := cell | none
    if side then
      let (r',old) ← replace r incoming rest
      return (.pair l r',old)
    else
      let (l',old) ← replace l incoming rest
      return (.pair l' r,old)

/-- One successful path exchange returns exactly the previous subtree and
makes the new subtree observable at that path immediately. -/
theorem replaced_path (h : replace c new path = some (out,old)) :
    atPath c path = some old ∧ atPath out path = some new := by
  induction path generalizing c out old with
  | nil => simp [replace] at h; rcases h with ⟨rfl,rfl⟩; exact ⟨rfl,rfl⟩
  | cons bit tail ih =>
    cases c with
    | hole | value => simp [replace] at h
    | pair l r =>
      cases bit with
      | false =>
        cases go : replace l new tail with
        | none => simp [replace,go] at h
        | some pair =>
          obtain ⟨l',old'⟩ := pair
          simp [replace,go] at h
          rcases h with ⟨rfl,rfl⟩
          exact ih go
      | true =>
        cases go : replace r new tail with
        | none => simp [replace,go] at h
        | some pair =>
          obtain ⟨r',old'⟩ := pair
          simp [replace,go] at h
          rcases h with ⟨rfl,rfl⟩
          exact ih go

theorem replace_typed (oldShape : Shaped g c root) (ty : select root path = some field)
    (newShape : Shaped g new field) (swapped : replace c new path = some (out,old)) :
    Shaped g out root ∧ Shaped g old field := by
  induction path generalizing c root out old with
  | nil => simp [replace] at swapped; rcases swapped with ⟨rfl,rfl⟩; cases ty; exact ⟨newShape,oldShape⟩
  | cons side path ih =>
    cases oldShape with
    | hole | value => simp [replace] at swapped
    | @pair l a r b hl hr =>
      cases side with
      | false =>
        cases go : replace l new path with
        | none => simp [replace,go] at swapped
        | some pair =>
          obtain ⟨l',prev⟩ := pair
          simp [replace,go] at swapped
          rcases swapped with ⟨rfl,rfl⟩
          have := ih hl ty go
          exact ⟨.pair this.1 hr,this.2⟩
      | true =>
        cases go : replace r new path with
        | none => simp [replace,go] at swapped
        | some pair =>
          obtain ⟨r',prev⟩ := pair
          simp [replace,go] at swapped
          rcases swapped with ⟨rfl,rfl⟩
          have := ih hr ty go
          exact ⟨.pair hl this.1,this.2⟩

def leafPaths : Ty → List (List Bool)
  | .pair a b => (leafPaths a).map (false :: ·) ++ (leafPaths b).map (true :: ·)
  | _ => [[]]

private theorem some_leaf (t : Ty) : ∃ q, q ∈ leafPaths t := by
  cases t with
  | pair a b =>
    obtain ⟨q,member⟩ := some_leaf a
    exact ⟨false::q,List.mem_append_left _ (List.mem_map.mpr ⟨q,member,rfl⟩)⟩
  | _ => exact ⟨[],by simp [leafPaths]⟩
termination_by sizeOf t

theorem atPath_append (c : Cell) (p q : List Bool) :
    atPath c (p ++ q) = (atPath c p).bind (fun x => atPath x q) := by
  induction p generalizing c with
  | nil => rfl
  | cons side p ih =>
    cases c with
    | value | hole => rfl
    | pair l r => exact ih _

def FullyPresent (c : Cell) (p : List Bool) (t : Ty) : Prop :=
  ∀ rel ∈ leafPaths t, ((atPath c (p ++ rel)).bind unpack).isSome

private theorem root_readable (shape : Shaped g c t) (init : FullyPresent c [] t) :
    ∃ v, unpack c = some v := by
  induction shape with
  | @hole t =>
    obtain ⟨q,mem⟩ := some_leaf t
    have imposs := init q mem
    cases q <;> simp [atPath,unpack] at imposs
  | value => exact ⟨_,rfl⟩
  | @pair l a r b hl hr ihl ihr =>
    obtain ⟨lv,lr⟩ := ihl (fun q hq => init (false::q)
      (List.mem_append_left _ (List.mem_map.mpr ⟨q,hq,rfl⟩)))
    obtain ⟨rv,rr⟩ := ihr (fun q hq => init (true::q)
      (List.mem_append_right _ (List.mem_map.mpr ⟨q,hq,rfl⟩)))
    exact ⟨.pair lv rv,by simp [unpack,lr,rr]⟩

private theorem selected_shape (shape : Shaped g c t) (selected : atPath c p = some slot)
    (type : select t p = some u) : Shaped g slot u := by
  induction p generalizing c t with
  | nil => cases selected; cases type; exact shape
  | cons side path ih =>
    cases shape with
    | hole | value => simp [atPath] at selected
    | pair hl hr =>
      cases side
      · exact ih hl selected type
      · exact ih hr selected type

theorem complete_access (shape : Shaped g c t) (selected : select t p = some u)
    (initialized : FullyPresent c p u) :
    ∃ slot v, atPath c p = some slot ∧ unpack slot = some v ∧ Typed g v u := by
  cases hp : atPath c p with
  | none =>
    obtain ⟨q,mem⟩ := some_leaf u
    have impossible := initialized q mem
    simp [atPath_append, hp] at impossible
  | some slot =>
    have sub := selected_shape shape hp selected
    have init : FullyPresent slot [] u := by
      intro q mem; simpa [atPath_append,hp] using initialized q mem
    obtain ⟨v,hv⟩ := root_readable sub init
    exact ⟨slot,v,rfl,hv,unpack_typed sub hv⟩

theorem replace_defined (found : atPath c p = some old) (incoming : Cell) :
    ∃ out, replace c incoming p = some (out,old) := by
  induction p generalizing c with
  | nil => cases found; exact ⟨incoming,by simp [replace]⟩
  | cons side p ih =>
    cases c with
    | hole | value => simp [atPath] at found
    | pair l r =>
      cases side with
      | false =>
        obtain ⟨v,h⟩ := ih (c := l) found
        simp [replace,h]
      | true =>
        obtain ⟨v,h⟩ := ih (c := r) found
        simp [replace,h]

/-- A checked partial move returns a typed value and leaves a well-shaped root
whose selected field is a hole. Moving a disjoint field remains possible. -/
theorem move_defined (shape : Shaped g c t) (selected : select t p = some u)
    (initialized : FullyPresent c p u) :
    ∃ old v out, atPath c p = some old ∧ unpack old = some v ∧ Typed g v u ∧
      replace c .hole p = some (out,old) ∧ Shaped g out t ∧ atPath out p = some .hole := by
  obtain ⟨old,v,hp,hv,typed⟩ := complete_access shape selected initialized
  obtain ⟨out,updated⟩ := replace_defined hp .hole
  exact ⟨old,v,out,hp,hv,typed,updated,(replace_typed shape selected .hole updated).1,
    (replaced_path updated).2⟩

def datumTree : Datum → Tree
  | .cons id l r => .cons id (datumTree l) (datumTree r)
  | .nil id | .bool id _ | .num id _ | .sym id _ => .atom id

def valueTree : Value → Tree
  | .pair l r => .pair (valueTree l) (valueTree r)
  | .datum d => datumTree d
  | _ => .copy

def tokens : Cell → Tree
  | .hole => .hole
  | .pair l r => .pair (tokens l) (tokens r)
  | .value v => valueTree v

theorem pack_tokens (v : Value) : tokens (pack v) = valueTree v := by
  induction v <;> simp_all [pack,tokens,valueTree]

theorem exchange_tokens (h : replace c new path = some (out,old)) (u : Nat) :
    count u (tokens out) + count u (tokens old) = count u (tokens c) + count u (tokens new) := by
  induction path generalizing c out old with
  | nil => simp [replace] at h; rcases h with ⟨rfl,rfl⟩; omega
  | cons side tail ih =>
    cases c with
    | hole | value => simp [replace] at h
    | pair l r =>
      cases side with
      | true =>
        cases go : replace r new tail with
        | none => simp [replace,go] at h
        | some pair =>
          obtain ⟨r',old'⟩ := pair
          simp [replace,go] at h
          rcases h with ⟨rfl,rfl⟩
          have := ih go
          simp [tokens,count]
          omega
      | false =>
        cases go : replace l new tail with
        | none => simp [replace,go] at h
        | some pair =>
          obtain ⟨l',old'⟩ := pair
          simp [replace,go] at h
          rcases h with ⟨rfl,rfl⟩
          have := ih go
          simp [tokens,count]
          omega

/-- Typed exchanges cover internal fields, whole roots with holes, and writes
through projected addresses. Cleanup owns only the detached old subtree. -/
theorem projected_exchange_cleanup
    (rootOK : Shaped g root rootTy) (sel : select rootTy path = some ty)
    (rhs : Typed g incoming ty) (install : replace root (pack incoming) path = some (out,old))
    (before : Partition bound ⟨tokens root,valueTree incoming :: others,work,retired⟩)
    (cleanup : Risp.Cleanup.Prefix ⟨tokens out,others,tokens old :: work,retired⟩ current) :
    Shaped g out rootTy ∧ Shaped g old ty ∧ atPath out path = some (pack incoming) ∧
    Partition bound current ∧ current.slot = tokens out ∧
    (current.work ≠ [] → ∃ next, Risp.Cleanup.clean current = some next) := by
  have shapes := replace_typed rootOK sel (pack_shaped rhs) install
  have init : Partition bound ⟨tokens out,others,tokens old :: work,retired⟩ := by
    intro u
    have was := before u
    have balanced := exchange_tokens install u
    rw [pack_tokens] at balanced
    simp only [Risp.Cleanup.total,Risp.Cleanup.forest] at was ⊢
    omega
  have stable : Partition bound current ∧ current.slot = tokens out := by
    induction cleanup with
    | entry => exact ⟨init,rfl⟩
    | step _ visit earlier =>
      have progress := Risp.Cleanup.cleanup_step visit
      exact ⟨fun t => (progress.2.2 t).trans (earlier.1 t),progress.1.trans earlier.2⟩
  exact ⟨shapes.1,shapes.2,(replaced_path install).2,stable.1,stable.2,Risp.Cleanup.cleanup_progress stable.1⟩

#print axioms complete_access
#print axioms move_defined
#print axioms projected_exchange_cleanup

end Risp.OwnedStore
