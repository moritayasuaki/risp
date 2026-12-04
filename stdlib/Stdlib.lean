import Std

/-! Executable denotation of the operations used by the three §24 procedures.
Datum nodes carry ghost identities. The allocation counter denotes the next
fresh identity. References can inspect a node and forward either child.
The call-depth parameter in this proof counts outstanding function activations. -/
namespace Risp.Stdlib

inductive Datum where
  | nil (id : Nat)
  | bool (id : Nat) (b : Bool)
  | num (id : Nat) (n : UInt32)
  | sym (id : Nat) (s : String)
  | cons (id : Nat) (head tail : Datum)
  deriving Repr, DecidableEq

inductive Value where
  | boolean (b : Bool)
  | word (n : UInt32)
  | symbol (s : String)
  | owned (tree : Datum)
  | shared (tree : Datum)
  deriving Repr, DecidableEq

inductive Expr where
  | var (id : Nat)
  | boolean (b : Bool)
  | word (n : UInt32)
  | nil
  | symbolDatum (s : Expr)
  | cons (h t : Expr)
  | add (a b : Expr)
  | callShared (name : String) (id : Nat)
  | matchRef (id : Nat) (nil : Expr) (bi : Nat) (b : Expr) (ni : Nat) (n : Expr)
      (si : Nat) (s : Expr) (hi ti : Nat) (c : Expr)
  deriving Repr

-- BEGIN checked standard library
def body : String → Option (Nat × Expr)
  | "is-cons" => some (0, (.matchRef 0 (.boolean false) 1 (.boolean false) 2 (.boolean false) 3 (.boolean false) 4 5 (.boolean true)))
  | "singleton-symbol" => some (0, (.cons (.symbolDatum (.var 0)) .nil))
  | "spine" => some (0, (.matchRef 0 (.word 0) 1 (.word 0) 2 (.word 0) 3 (.word 0) 4 5 (.add (.word 1) (.callShared "spine" 5))))
  | _ => none
-- END checked standard library

abbrev Env := List (Nat × Value)
abbrev Outcome := Option (Value × Nat)
abbrev Dispatch := String → Value → Nat → Outcome

def eval (call : Dispatch) (env : Env) (fresh : Nat) : Expr → Outcome
  | .var i => (env.lookup i).map (·, fresh)
  | .boolean b => some (.boolean b, fresh)
  | .word n => some (.word n, fresh)
  | .nil => some (.owned (.nil fresh), fresh + 1)
  | .symbolDatum s => do
    let (.symbol s, k) ← eval call env fresh s | none
    return (.owned (.sym k s), k+1)
  | .cons h t => do
    let (.owned h, k) ← eval call env fresh h | none
    let (.owned t, k) ← eval call env k t | none
    return (.owned (.cons k h t), k+1)
  | .add a b => do
    let (.word x, k) ← eval call env fresh a | none
    let (.word y, k) ← eval call env k b | none
    return (.word (x + y), k)
  | .callShared f i => do
    let .shared d ← env.lookup i | none
    call f (.shared d) fresh
  | .matchRef i en bi eb ni ew si es hi ti ec => do
    let .shared d ← env.lookup i | none
    match d with
    | .nil _ => eval call env fresh en
    | .bool _ b => eval call ((bi, .boolean b)::env) fresh eb
    | .num _ n => eval call ((ni, .word n)::env) fresh ew
    | .sym _ s => eval call ((si, .symbol s)::env) fresh es
    | .cons _ h t => eval call ((ti,.shared t)::(hi,.shared h)::env) fresh ec

def run : Nat → Dispatch
  | 0, _, _, _ => none
  | d+1, name, arg, fresh => do
    let (formal, e) ← body name
    eval (run d) [(formal, arg)] fresh e

def consTag : Datum → Bool
  | .cons .. => true
  | _ => false

def spineLength : Datum → Nat
  | .cons _ _ t => 1 + spineLength t
  | _ => 0

theorem isCons_contract (d : Datum) (fresh depth : Nat) :
    run (depth+1) "is-cons" (.shared d) fresh = some (.boolean (consTag d), fresh) := by
  cases d <;> rfl

theorem spine_contract (d : Datum) (fresh depth : Nat) :
    run (spineLength d + depth + 1) "spine" (.shared d) fresh =
      some (.word (UInt32.ofNat (spineLength d)), fresh) := by
  induction d with
  | cons id h t ihh iht =>
    have step : spineLength (.cons id h t) + depth = spineLength t + depth + 1 := by
      simp [spineLength, Nat.add_comm, Nat.add_left_comm]
    rw [Nat.add_one, run, step]
    simp [body, eval, iht, spineLength]
  | _ => rfl

/-- The returned node identities are consecutive, fresh and pairwise distinct.
The caller supplies a counter above all previously allocated identities. -/
theorem singleton_contract (s : String) (fresh depth : Nat) :
    run (depth+1) "singleton-symbol" (.symbol s) fresh =
      some (.owned (.cons (fresh+2) (.sym fresh s) (.nil (fresh+1))), fresh+3) := by
  rfl

/-- A call with a borrowed datum keeps the owner available to the continuation. -/
def inspectThenMove (depth : Nat) (owner : Datum) (fresh : Nat) :
    Option (Value × (Value × Datum) × Nat) := do
  let (b, k) ← run depth "is-cons" (.shared owner) fresh
  let (n, k) ← run depth "spine" (.shared owner) k
  return (b, (n, owner), k)

theorem inspectThenMove_contract (d : Datum) (k : Nat) :
    inspectThenMove (spineLength d + 1) d k =
      some (.boolean (consTag d), (.word (UInt32.ofNat (spineLength d)), d), k) := by
  simp [inspectThenMove, isCons_contract, spine_contract d k 0]

#print axioms isCons_contract
#print axioms spine_contract
#print axioms singleton_contract
#print axioms inspectThenMove_contract

end Risp.Stdlib
