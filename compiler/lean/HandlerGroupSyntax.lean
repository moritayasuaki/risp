import HandlerExtension

/-! Source expressions for handler modules with direct and indirect calls.
Local numbers are lexical indices, independent of the generated Rust
function and frame slot numbers. -/
namespace Risp.HandlerGroup
open IOFront (Ty)
open IOCompiler (Val)

inductive Op where
  | add | isZero | format | concat | equal | tail
  | print | eprint | readLine | writeFile | readFile | signalPending
  deriving Repr, DecidableEq

/-- Remove the first Unicode scalar, with the empty string as a fixed point. -/
def stringTail (s : String) := String.ofList s.toList.tail

@[simp] theorem stringTail_length (s : String) : (stringTail s).length = s.length - 1 := by
  simp [stringTail, String.length_toList]

theorem stringTail_lt {s : String} (h : s ≠ "") : (stringTail s).length < s.length := by
  have pos : s.length ≠ 0 := by simpa using h
  rw [stringTail_length]
  omega

structure Operation where
  key : String
  params : List Ty
  result : Ty
  deriving Repr

mutual
inductive Expr where
  | lit (v : Val)
  | localVar (index : Nat)
  | op (kind : Op) (site : Nat) (args : List Expr)
  | call (name : String) (actuals : List Ty) (args : List Expr)
  | fnVal (name : String) (ty : Ty) (actuals : List Ty)
  | lambda (site : Nat) (captures : List (Nat × Ty)) (params : List Ty) (result : Ty) (body : Expr)
  | invoke (ty : Ty) (target : Expr) (args : List Expr)
  | branch (test yes no : Expr)
  | block (xs : List Expr)
  | letIn (index : Nat) (ty : Ty) (value rest : Expr)
  | perform (site : Nat) (op : Operation) (args : List Expr)
  | handle (body : Expr) (clauses : List Arm) (answer : Ty)
  deriving Repr

/-- Each clause receives its captures, the operation arguments and a
one-shot token. The deferred action receives only saved values and the
resumed answer. All clauses share the same handler boundary. -/
inductive Arm where
  | mk (op : Operation) (site : Nat) (before : List Expr) (reply : Expr) (after : List Expr)
      (captures saved : List (Nat × Ty))
  deriving Repr
end

def Arm.op : Arm → Operation | .mk op .. => op

structure Defn where
  name : String
  params : List Ty
  result : Ty
  body : Expr
  generics : List (String × Bool) := []
  deriving Repr

structure Module where
  defs : List Defn
  keys : List String := []
  deriving Repr

/-- Stable lexical names use the byte offset of the lambda. These names
cannot be spelled as user binders. Rust numbering is independent. -/
def lambdaName (site : Nat) := s!"#closure{site}"

mutual
  def lifted : Expr → List Defn
    | .lit _ | .localVar _ | .fnVal .. => []
    | .op _ _ xs | .call _ _ xs | .block xs => liftedList xs
    | .invoke _ target args => lifted target ++ liftedList args
    | .lambda site caps params result body =>
      ⟨lambdaName site, caps.map Prod.snd ++ params, result, body, []⟩ :: lifted body
    | .branch test yes no => lifted test ++ lifted yes ++ lifted no
    | .letIn _ _ rhs rest => lifted rhs ++ lifted rest
    | .perform _ _ args => liftedList args
    | .handle body arms _ => lifted body ++ liftedArms arms

  def liftedArm : Arm → List Defn
    | .mk _ _ pre reply post _ _ => liftedList pre ++ lifted reply ++ liftedList post

  def liftedArms : List Arm → List Defn
    | [] => []
    | a :: more => liftedArm a ++ liftedArms more

  def liftedList : List Expr → List Defn
    | [] => []
    | x :: xs => lifted x ++ liftedList xs
end

def definitions : List Defn → List Defn
  | [] => []
  | f :: fs => f :: (lifted f.body ++ definitions fs)

def Module.functions (m : Module) := definitions m.defs

end Risp.HandlerGroup
