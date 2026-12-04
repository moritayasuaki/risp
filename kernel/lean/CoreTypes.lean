import CoreReader

namespace Risp.Core

mutual
inductive Ty where
  | unit | bool | word | symbol | datum
  | pair (left right : Ty)
  | function (inputs : TyList) (result : Ty)
  | var (name : String)
  deriving Repr, Inhabited, DecidableEq

inductive TyList where
  | nil | cons (head : Ty) (tail : TyList)
  deriving Repr, Inhabited, DecidableEq
end

def TyList.toList : TyList → List Ty
  | .nil => []
  | .cons h t => h :: t.toList

def Ty.fn (args : List Ty) (result : Ty) : Ty := .function (args.foldr TyList.cons .nil) result

inductive Mode where
  | owned | mutOwner | shared
  deriving Repr, Inhabited, DecidableEq, BEq

structure Formal where
  id : Nat
  mode : Mode
  ty : Ty
  deriving Repr, Inhabited

structure Sig where
  vars : List (String × Bool)
  params : List Formal
  result : Ty
  deriving Repr, Inhabited

abbrev Globals := String → Option Sig

abbrev Bounds := List (String × Bool)
abbrev Subst := List (String × Ty)

mutual
def Ty.subst (s : Subst) : Ty → Ty
  | .var n => (s.lookup n).getD (.var n)
  | .pair a b => .pair (a.subst s) (b.subst s)
  | .function as r => .function (as.subst s) (r.subst s)
  | t => t
def TyList.subst (s : Subst) : TyList → TyList
  | .nil => .nil
  | .cons a b => .cons (a.subst s) (b.subst s)
end

def Ty.copyable (bounds : Bounds) : Ty → Bool
  | .var n => (bounds.lookup n).getD false
  | .datum => false
  | .pair a b => a.copyable bounds && b.copyable bounds
  | _ => true

inductive Copy (bounds : Bounds) : Ty → Prop where
  | unit : Copy bounds .unit
  | word : Copy bounds .word
  | bool : Copy bounds .bool
  | symbol : Copy bounds .symbol
  | function : Copy bounds (.function ps r)
  | pair : Copy bounds a → Copy bounds b → Copy bounds (.pair a b)
  | var : bounds.lookup n = some true → Copy bounds (.var n)

theorem copy_iff (bs : Bounds) (t : Ty) : t.copyable bs = true ↔ Copy bs t := by
  constructor
  · intro ok
    match t with
    | .unit => exact .unit
    | .bool => exact .bool
    | .word => exact .word
    | .symbol => exact .symbol
    | .function .. => exact .function
    | .datum => contradiction
    | .pair a b =>
      simp only [Ty.copyable, Bool.and_eq_true] at ok
      exact .pair ((copy_iff bs a).1 ok.1) ((copy_iff bs b).1 ok.2)
    | .var n =>
      apply Copy.var
      cases h : bs.lookup n with
      | none => simp [Ty.copyable,h] at ok
      | some b => simpa [Ty.copyable,h] using ok
  · intro ok
    induction ok <;> simp_all [Ty.copyable]

def Sig.instantiate (s : Sig) (bounds : Bounds) (args : List Ty) : Option Sig := do
  guard (s.vars.length == args.length)
  let pairs := s.vars.zip args
  guard (pairs.all fun ((_,b),t) => !b || t.copyable bounds)
  let sub := pairs.map fun ((n,_),t) => (n,t)
  return ⟨[], s.params.map (fun p => { p with ty := p.ty.subst sub }), s.result.subst sub⟩

theorem copy_substitution {bs : Bounds} {t : Ty} (cp : Copy bs t)
    {actual : Subst} {outer : Bounds}
    (bounds : ∀ x, bs.lookup x = some true → Copy outer ((actual.lookup x).getD (.var x))) :
    Copy outer (t.subst actual) := by
  induction cp with
  | pair _ _ ia ib => exact .pair ia ib
  | var bound => exact bounds _ bound
  | unit => exact .unit
  | word => exact .word
  | bool => exact .bool
  | symbol => exact .symbol
  | function => exact .function

mutual
def Ty.scoped (vars : Bounds) : Ty → Bool
  | .pair a b => a.scoped vars && b.scoped vars
  | .function ps r => ps.scoped vars && r.scoped vars
  | .var n => (vars.lookup n).isSome
  | _ => true
def TyList.scoped (vars : Bounds) : TyList → Bool
  | .nil => true
  | .cons h t => h.scoped vars && t.scoped vars
end

def Sig.scoped (s : Sig) : Bool :=
  (s.vars.map Prod.fst).Nodup && (s.params.map Formal.id).Nodup &&
  s.params.all (fun p => p.ty.scoped s.vars) && s.result.scoped s.vars

end Risp.Core

namespace Risp.Host

inductive HostDatum where
  | nil | boolean (b : Bool) | word (n : UInt32) | symbol (s : String)
  | cons (left right : HostDatum)
  deriving Repr, DecidableEq, Inhabited

def HostDatum.valid : HostDatum → Bool
  | .symbol s => Risp.LastUse.Front.validSymbol s
  | .cons l r => l.valid && r.valid
  | _ => true

end Risp.Host
