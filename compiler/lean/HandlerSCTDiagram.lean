import HandlerSCTFrontier

/-!
A path through a multi-valued decision diagram tests one output
slot at a time. Alternatives on the same arc share the suffix.
-/
namespace Risp.HandlerGroup.SizeChange.Symbolic

abbrev Domains := List (List Arc)

def Represents : Domains → List Arc → Prop
  | [], [] => True
  | d :: ds, a :: xs => a ∈ d ∧ Represents ds xs
  | _, _ => False

structure Cube where
  src : String
  dst : String
  slots : Domains
  deriving DecidableEq, Repr

def Holds (c : Cube) (g : Graph) : Prop :=
  c.src = g.src ∧ c.dst = g.dst ∧ Represents c.slots g.arcs

def Member (cs : List Cube) (g : Graph) : Prop := ∃ c ∈ cs, Holds c g

end Risp.HandlerGroup.SizeChange.Symbolic
