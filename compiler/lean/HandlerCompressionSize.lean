import HandlerCompression

namespace Risp.HandlerGroup.Recompress

def sides (s : System) : List Seq := s.flatMap (fun e => [e.1,e.2])
def mass (s : System) : Nat := ((sides s).map List.length).sum
def countVar : Seq → Nat
  | [] => 0
  | .var _ :: xs => countVar xs + 1
  | .lit _ :: xs => countVar xs
def variables (s : System) : Nat := ((sides s).map countVar).sum

def Fits (k n : Nat) (s : System) : Prop :=
  s.length ≤ k ∧ variables s ≤ k ∧ mass s ≤ n

def Short (f : Valuation) (n : Nat) := ∀ i, (f i).length ≤ n

def Has (s : System) (n : Nat) := ∃ f, Models f s ∧ Short f n

def Step (k n factor : Nat) : Prop :=
  ∀ s, Fits k n s → ∀ d, Has s (d+1) →
    ∃ t, Fits k n t ∧ Has t d ∧ ∀ b, Has t b → Has s (factor * (b+1))

end Risp.HandlerGroup.Recompress
