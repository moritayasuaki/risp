import ContLinearity
import IOFront

/-! Independent reading of the explicit CPS fragment. The ordinary I/O frontend
resolves names, checks the data types, lifts captures, and preserves byte sites.
We walk its output together with the original syntax to distinguish a transfer
from an ordinary function call and recover a linear body at each CPS entry. -/
namespace Risp.ContFront
open IOReader (Tree)
open IOCompiler (Expr Args)
open ContLinear (Code)

private def site : Tree → Nat
  | .atom _ i | .group _ i | .text _ i => i

mutual
private def hasAtom (name : String) : Tree → Bool
  | .atom s _ => s == name
  | .group xs _ => listHasAtom name xs
  | .text .. => false
private def listHasAtom (name : String) : List Tree → Bool
  | [] => false
  | x :: xs => hasAtom name x || listHasAtom name xs
end

private def sourceBody : Tree → Except String Tree
  | .group [.atom "def" _,.atom _ _,.group _ _,.group _ _,_,body] _ => pure body
  | _ => throw "expected a function definition"

private def cpsEntry (d : IOFront.Definition) : Bool :=
  match d.params.getLast? with | some (.contTy ..) => true | _ => false

/-- Originals of lifted bodies. The byte offset of a body uniquely identifies
its occurrence even when two continuation literals have identical spelling. -/
private def lifted : Nat → Tree → List (Nat × Tree)
  | n+1, .group [.atom "cont" _, .group _ _, _, body] _
  | n+1, .group [.atom "lambda" _, .group _ _, _, body] _ =>
      (site body,body) :: lifted n body
  | n+1, .group xs _ => xs.flatMap (lifted n)
  | _, _ => []

private def flatArgs : Args → List Expr
  | .nil => []
  | .cons x xs => x :: flatArgs xs

private def args (xs : List Expr) : Args := xs.foldr Args.cons .nil

mutual
/-- The resolved IR shares value and invoke constructors. Verify the original
spelling at ordinary operand boundaries. Lifted bodies have their own checks. -/
private def ordinarySyntax : Tree → Bool
  | .group (.atom "lambda" _ :: _) _ => true
  | .group (.atom "cont" _ :: _) _ | .group (.atom "resume" _ :: _) _ => false
  | .group xs _ => ordinarySyntaxList xs
  | _ => true
private def ordinarySyntaxList : List Tree → Bool
  | [] => true
  | x :: xs => ordinarySyntax x && ordinarySyntaxList xs
end

private structure Context where
  cpsNames : List String
  scratch : Nat
  protectedId : Option Nat := none

mutual
/-- Reusable function values may be copied, stored, captured and invoked.
No operand, even deep inside an
invocation or capture list, can read the held continuation as a value. -/
private def operand (ctx : Context) : Expr → Bool
  | .lit _ => true
  | .place i _ => ctx.protectedId != some i
  | .fnVal .. => true
  | .close _ _ xs => operands ctx xs
  | .call name xs => !ctx.cpsNames.contains name && operands ctx xs
  | .invoke f xs => operand ctx f && operands ctx xs
  | .pair a b => operand ctx a && operand ctx b
  | .scalar _ xs | .host _ _ xs => operands ctx xs
  | .branch t y n => operand ctx t && operand ctx y && operand ctx n
  | .block e => operand ctx e
  | .bind _ _ e b | .dropThen e b => operand ctx e && operand ctx b
private def operands (ctx : Context) : Args → Bool
  | .nil => true
  | .cons x xs => operand ctx x && operands ctx xs
end

private def owned (held : Option Nat) (e : Expr) : Bool :=
  match held, e with
  | some k, .place id [] => k == id
  | _, _ => false

private def stripped : Tree → Tree
  | .group [.atom "drop" _, e] _ => e
  | t => t

private def ordinaryEnd : (k : Option Nat) → Code false → Except String (Code k.isSome)
  | none, c => pure c
  | some _, _ => throw "missing tail resumption or forwarding"

private def linearEnd : (k : Option Nat) → Code true → Except String (Code k.isSome)
  | some _, c => pure c
  | none, _ => throw "continuation used outside its owning tail"

private def freshSyntax : Tree → Bool
  | .group [.atom "cont" _, _, _, _] _ => true
  | _ => false

/-- Arguments have already been checked against the target's full signature,
including its continuation input and answer. Recover the ownership transfer
from the final operand and retain the evaluation of a computed target. -/
private def controlCall (ctx : Context) (held : Option Nat) (dst : Sum String Expr)
    (sourceArgs : List Tree) (es : Args) : Except String (Code held.isSome) := do
  let xs := flatArgs es
  let some final := xs.getLast? | throw "missing continuation"
  let vs := args xs.dropLast
  unless ordinarySyntaxList sourceArgs.dropLast && operands ctx vs do throw "invalid data argument to CPS call"
  match held with
  | some _ =>
    unless owned held final do throw "tail forwarding requires the owned continuation"
    linearEnd held (match dst with | .inl name => .forward name vs | .inr f => .forwardVia f vs)
  | none =>
    let some tree := sourceArgs.getLast? | throw "missing fresh continuation literal"
    unless freshSyntax tree do throw "expected a fresh continuation literal"
    let (target,caps) ← match final with
      | .fnVal name _ => pure (name, Args.nil)
      | .close name _ caps => pure (name,caps)
      | _ => throw "expected a lifted continuation body"
    unless operands ctx caps do throw "continuation used as a capture"
    ordinaryEnd held (match dst with
      | .inl name => .fresh name vs (site tree) caps target
      | .inr f => .freshVia f vs (site tree) caps target)

mutual
private def lower (ctx : Context) (held : Option Nat) : (fuel : Nat) → Tree → Expr →
    Except String (Code held.isSome)
  | 0, _, _ => throw "continuation body exceeds source size"
  | n+1, src, e => do
    match src, e with
    | .group [.atom "if" _, condition, y, no] _, .branch t a b =>
      unless ordinarySyntax condition && operand ctx t do throw "invalid control use in condition"
      return .branch t (← lower ctx held n y a) (← lower ctx held n no b)
    | .group (.atom "begin" _ :: ss) _, .block body => lowerBlock ctx held n ss body
    | .group [.atom "resume" _, _, value] off, .invoke k (.cons arg .nil) =>
      unless owned held k && ordinarySyntax value && operand ctx arg do throw "resume requires the owned continuation and an ordinary argument"
      linearEnd held (.resume off arg)
    | .group (.atom "invoke" _ :: callee :: sourceArgs) _, .invoke f es =>
      unless ordinarySyntax callee && operand ctx f do throw "invalid control use in indirect target"
      if sourceArgs.getLast?.any freshSyntax || (flatArgs es).getLast?.any (owned held) then
        controlCall ctx held (.inr f) sourceArgs es
      else
        unless ordinarySyntaxList sourceArgs && operands ctx es do throw "invalid control use in indirect operands"
        ordinaryEnd held (.ret (.invoke f es))
    | .group (.atom _ _ :: sourceArgs) _, .call name es
    | .group (.group (.atom "inst" _ :: _) _ :: sourceArgs) _, .call name es =>
      if ctx.cpsNames.contains name then
        controlCall ctx held (.inl name) sourceArgs es
      else
        unless ordinarySyntaxList sourceArgs && operands ctx es do throw "invalid control use in ordinary call"
        ordinaryEnd held (.call name es)
    | _, _ =>
      unless ordinarySyntax src && operand ctx e do throw "continuation used as an ordinary value"
      ordinaryEnd held (.ret e)

private def lowerBlock (ctx : Context) (held : Option Nat) : (fuel : Nat) → List Tree → Expr →
    Except String (Code held.isSome)
  | n+1, [last], e => lower ctx held n last e
  | n+1, .group [.atom "let" _,_,_,rhs] _ :: rest, .bind id _ x tail => do
    return .bind id (← lower ctx none n rhs x) (← lowerBlock ctx held n rest tail)
  | n+1, s :: rest, .dropThen x tail => do
    return .bind ctx.scratch (← lower ctx none n (stripped s) x) (← lowerBlock ctx held n rest tail)
  | _, _, _ => throw "unsupported continuation block"
end

private def entry (ctx : Context) (bodies : List (Nat × Tree)) (fuel : Nat) (d : IOFront.Definition) :
    Except String (Sum (String × ContLinear.Decl false) (String × ContLinear.Decl true)) := do
  let some body := bodies.lookup d.bodyOffset | throw "missing original body"
  unless d.result.dataType && IOFront.Ty.validParams d.params d.result && d.locals.all (·.2.dataType) do
    throw "Cont must be the final parameter of a function with the same answer type"
  let ctx := {ctx with scratch := (d.locals.map Prod.fst ++ d.decl.params).foldl max 0 + 1}
  if ctx.cpsNames.contains d.name then
    let some k := d.decl.params.getLast? | throw "missing continuation binder"
    return .inr (d.name, ⟨d.decl.params.dropLast,← lower {ctx with protectedId := some k} (some k) fuel body d.decl.body⟩)
  return .inl (d.name, ⟨d.decl.params,← lower ctx none fuel body d.decl.body⟩)

structure Tables where
  ordinary : List (String × ContLinear.Decl false)
  cps : List (String × ContLinear.Decl true)

def Tables.module (t : Tables) : ContLinear.Module :=
  {ordinary := fun n => t.ordinary.lookup n, cps := fun n => t.cps.lookup n}

def tables (bytes : ByteArray) : Except String (IOFront.Module × Tables) := do
  let trees ← IOReader.read bytes
  let fuel := bytes.size + 2
  let originals ← trees.mapM sourceBody
  let origins := originals.flatMap fun t => (site t,t) :: lifted fuel t
  let hasFresh := originals.any (hasAtom "cont")
  let checked ← IOFront.prepareTrees trees fuel (some hasFresh)
  let names := (checked.filter cpsEntry).map (·.name)
  let ds ← checked.mapM (entry ⟨names,0,none⟩ origins fuel)
  let os := ds.filterMap Sum.getLeft?
  let ls := ds.filterMap Sum.getRight?
  return (checked,⟨os,ls⟩)

def elaborate (bytes : ByteArray) : Except String (IOFront.Module × ContLinear.Module) :=
  (fun (defs,t) => (defs,t.module)) <$> tables bytes

def prepare (bytes : ByteArray) : Except String ContLinear.Module :=
  Prod.snd <$> elaborate bytes

end Risp.ContFront
