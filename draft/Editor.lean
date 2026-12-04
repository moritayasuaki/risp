import Std

namespace Risp.Editor

inductive SortTag where
  | expression | typeSlot
  deriving DecidableEq, Repr

structure Goal where
  id : Nat
  sort : SortTag
  deriving DecidableEq, Repr

/-- Closed proper S-expressions represented by their atom, nil and cons constructors. -/
inductive Raw where
  | atom (s : String)
  | string (s : String)
  | nil
  | cons (a b : Raw)
  deriving Repr, DecidableEq

def form (head : String) (args : List Raw) : Raw :=
  Raw.cons (.atom head) (args.foldr Raw.cons .nil)

/-- Literal quotation payloads are closed and opaque. The last two constructors
    record the rule chosen by the external editor at that occurrence. -/
inductive Draft where
  | atom (s : String)
  | string (s : String)
  | nil
  | cons (a b : Draft)
  | quote (d : Raw)
  | hole (h : Goal)
  | repeatPair (e : Draft)
  | persist (ty e : Draft)
  deriving Repr

def fill (h : Goal) (fragment : Draft) : Draft → Draft
  | .hole id => if id = h then fragment else .hole id
  | .cons a b => .cons (fill h fragment a) (fill h fragment b)
  | .repeatPair e => .repeatPair (fill h fragment e)
  | .persist ty e => .persist (fill h fragment ty) (fill h fragment e)
  | t => t

/-- Expand the whole completed source. Both copies of a repeated operand use
    the same assignment to its source decisions. -/
def elaborate (choice : Goal → Raw) : Draft → Raw
  | .atom s => .atom s
  | .string s => .string s
  | .nil => .nil
  | .cons a b => .cons (elaborate choice a) (elaborate choice b)
  | .quote d => form "quote" [d]
  | .hole h => choice h
  | .repeatPair e => form "pair" [elaborate choice e, elaborate choice e]
  | .persist ty e =>
    form "splice" [.nil, elaborate choice ty, form "lift" [elaborate choice ty, elaborate choice e]]

def composed (choice : Goal → Raw) (h : Goal) (fragment : Draft) (x : Goal) : Raw :=
  if x = h then elaborate choice fragment else choice x

theorem refine_composes (t fragment : Draft) (h : Goal) (choice : Goal → Raw) :
    elaborate choice (fill h fragment t) = elaborate (composed choice h fragment) t := by
  induction t with
  | hole x => by_cases b : x = h <;> simp [fill, elaborate, composed, b]
  | _ => simp_all [fill, elaborate]

/-- Every accepted completion of a refinement induces an accepted completion
    of the source draft producing exactly the same prepared result. -/
theorem refinement_preserves_preparation {Result : Type} (prepare : Raw → Result)
    (t fragment : Draft) (h : Goal) (choice : Goal → Raw) (result : Result)
    (accepted : prepare (elaborate choice (fill h fragment t)) = result) :
    ∃ original : Goal → Raw, elaborate original t = elaborate choice (fill h fragment t)
      ∧ prepare (elaborate original t) = result := by
  exact ⟨composed choice h fragment, (refine_composes ..).symm,
    (congrArg prepare (refine_composes ..)).symm.trans accepted⟩

def goals : Draft → List Goal
  | .hole h => [h]
  | .cons a b | .persist a b => goals a ++ goals b
  | .repeatPair a => goals a
  | _ => []

theorem closed_choice_independent (t : Draft) (closed : goals t = [])
    (a b : Goal → Raw) : elaborate a t = elaborate b t := by
  induction t with
  | hole h => simp [goals] at closed
  | _ => simp_all [goals, elaborate]

inductive Outcome (Result : Type) where
  | incomplete (goals : List Goal)
  | checked (result : Result)

def prepareDraft {Result : Type} (prepare : Raw → Result) (t : Draft) : Outcome Result :=
  match goals t with
  | [] => .checked (prepare (elaborate (fun _ => .nil) t))
  | h :: hs => .incomplete (h :: hs)

theorem closed_uses_kernel {Result : Type} (prepare : Raw → Result) (t : Draft)
    (closed : goals t = []) (answers : Goal → Raw) :
    prepareDraft prepare t = .checked (prepare (elaborate answers t)) := by
  simp [prepareDraft, closed, closed_choice_independent t closed (fun _ => .nil) answers]

theorem open_before_preparation {Result : Type} (prepare : Raw → Result)
    (t : Draft) (openGoals : goals t ≠ []) :
    prepareDraft prepare t = .incomplete (goals t) := by
  cases h : goals t with
  | nil => contradiction
  | cons h hs => simp [prepareDraft, *]

#print axioms refine_composes
#print axioms refinement_preserves_preparation
#print axioms closed_choice_independent
#print axioms closed_uses_kernel
#print axioms open_before_preparation

end Risp.Editor
