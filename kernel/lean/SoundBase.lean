import GenericCalls
import PrimitiveSafety

namespace Risp.Core.Sound

/-- The depth limit applies to nested calls. A stuck operation is a distinct
result so that excluding faults is a substantive theorem even for recursion. -/
inductive Result (α : Type) where
  | ok (value : α)
  | timeout
  | fault
  deriving Repr

def Safe (P : α → Prop) : Result α → Prop
  | .ok a => P a
  | .timeout => True
  | .fault => False

def Result.thenDo (x : Result α) (k : α → Result β) : Result β :=
  match x with
  | .ok a => k a
  | .timeout => .timeout
  | .fault => .fault

theorem Safe.thenDo {x : Result α} {P : α → Prop} {Q : β → Prop}
    (ok : Safe P x) {k : α → Result β} (next : ∀ a, P a → Safe Q (k a)) :
    Safe Q (x.thenDo k) := by
  cases x with
  | ok a => exact next a ok
  | timeout => trivial
  | fault => contradiction

end Risp.Core.Sound
