import Std

/-! A word represents a concatenation of characters and arbitrary text
values. Each occurrence of a variable denotes the same successful read. -/
namespace Risp.HandlerGroup.Strings
abbrev World := List String

inductive Part where
  | text (c : Char)
  | var (n : Nat)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

abbrev Word := List Part

def chars (w : World) : Part → List Char
  | .text c => [c]
  | .var i => (w[i]?.getD "").toList

def eval (w : World) (ts : List Part) := ts.flatMap (chars w)

def fixedPart : Part → Bool
  | .text _ => true
  | .var _ => false

theorem fixed_eval (w : World) {a : Word} (h : a.all fixedPart = true) :
    eval w a = eval [] a := by
  induction a with
  | nil => rfl
  | cons p a ih =>
    cases p <;> simp_all [eval, fixedPart, chars]

end Risp.HandlerGroup.Strings
