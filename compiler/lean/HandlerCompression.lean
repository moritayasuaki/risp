import Std

/-! Word equations with free variables and a countable alphabet.
Only the finite support of the explicit equations needs to be retained. -/
namespace Risp.HandlerGroup.Recompress

inductive Atom where
  | lit (a : Nat)
  | var (i : Nat)
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr

abbrev Seq := List Atom
abbrev System := List (Seq × Seq)
abbrev Valuation := Nat → List Nat

def expand (f : Valuation) : Atom → List Nat
  | .lit a => [a]
  | .var i => f i

def eval (f : Valuation) (u : Seq) := u.flatMap (expand f)
def Models (f : Valuation) (s : System) := ∀ e ∈ s, eval f e.1 = eval f e.2

end Risp.HandlerGroup.Recompress
