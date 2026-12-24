import MachinePrefixes

namespace Risp.Machine.Primitives
open Risp.Core (Prim Ty Subst Module)
open Risp.CallMachine (Value Typed)
open Risp.Cleanup (count forest occurrence)
open Risp.OwnedStore (valueTree datumTree)

inductive Values (globals : Risp.Core.Globals) : List Value → List Ty → Prop where
  | nil : Values globals [] []
  | cons : Typed globals x t → Values globals xs ts → Values globals (x::xs) (t::ts)

/-- Operation meanings for the closed core primitive family. Argument order is
source order. The counter also determines the observable ghost id of new data. -/
inductive Application (fresh : Nat) : Prim → List Value → Value → Nat → Prop where
  | pair : Application fresh (.pair l r) [a,b] (.pair a b) fresh
  | cons : Application fresh .cons [.datum a,.datum b] (.datum (.cons fresh a b)) (fresh+1)
  | boolDatum : Application fresh .toBoolDatum [.boolean b] (.datum (.bool fresh b)) (fresh+1)
  | numDatum : Application fresh .toNumDatum [.word n] (.datum (.num fresh n)) (fresh+1)
  | symDatum : Application fresh .toSymDatum [.symbol s] (.datum (.sym fresh s)) (fresh+1)
  | add : Application fresh .add [.word a,.word b] (.word (a+b)) fresh
  | isZero : Application fresh .isZero [.word a] (.boolean (a == 0)) fresh
  | symbolEqual : Application fresh .symbolEqual [.symbol a,.symbol b] (.boolean (a == b)) fresh

/-- For *every* instantiation of the primitive interface, type-correct operands
have a result of its declared ground type. This includes generic pairs. -/
theorem application_total {m : Module} (p : Prim) (sub : Subst) (fresh : Nat)
    (argsOK : Values m.program.globals args (p.interface.1.map (Ty.subst sub))) :
    ∃ v k, Application fresh p args v k ∧ Typed m.program.globals v (p.interface.2.subst sub) := by
  cases p with
  | pair l r =>
    cases argsOK with | cons ha hs => cases hs with | cons hb hn => cases hn; exact ⟨_,_,.pair,.pair ha hb⟩
  | cons =>
    cases argsOK with | cons ha hs => cases hs with | cons hb hn =>
      cases hn; cases ha with | datum da => cases hb with | datum db =>
        exact ⟨_,_,.cons,.datum (by simp [Risp.CallMachine.datumValid,da,db])⟩
  | add =>
    cases argsOK with | cons ha hs => cases hs with | cons hb hn =>
      cases hn; cases ha; cases hb; exact ⟨_,_,.add,.word⟩
  | symbolEqual =>
    cases argsOK with | cons ha hs => cases hs with | cons hb hn =>
      cases hn; cases ha; cases hb; exact ⟨_,_,.symbolEqual,.boolean⟩
  | toBoolDatum =>
    cases argsOK with | cons ha hn => cases hn; cases ha; exact ⟨_,_,.boolDatum,.datum rfl⟩
  | toNumDatum =>
    cases argsOK with | cons ha hn => cases hn; cases ha; exact ⟨_,_,.numDatum,.datum rfl⟩
  | toSymDatum =>
    cases argsOK with | cons ha hn =>
      cases hn; cases ha with | symbol ok => exact ⟨_,_,.symDatum,.datum ok⟩
  | isZero =>
    cases argsOK with | cons ha hn => cases hn; cases ha; exact ⟨_,_,.isZero,.boolean⟩

def resumed (s : State) (v : Value) (next : Nat) (stack : List Operand) (tail : List Task) : State :=
  {s with nextToken := next, operands := .value v :: stack, work := tail}

/-- The actual evaluator implements the primitive meaning in one continuation
transition. Its store, suspended calls, roots and retirement list are unchanged. -/
theorem application_step (s : State) (ap : Application s.nextToken p args v next)
    (input : s.operands = (args.reverse.map Operand.value) ++ stack)
    (work : s.work = .primitive p :: tail) :
    transition m s = .ok (resumed s v next stack tail) := by
  obtain ⟨store,root,fresh,act,retired,ops,worklist⟩ := s
  dsimp at input work ap
  subst ops; subst worklist
  cases ap <;> rfl

theorem application_preserves (s : State) (ok : Accounted s)
    (ap : Application s.nextToken p args v next)
    (input : s.operands = (args.reverse.map Operand.value) ++ stack)
    (work : s.work = .primitive p :: tail) : Accounted (resumed s v next stack tail) := by
  intro t
  have before := ok t
  cases ap <;> simp only [currentAccount,work,input,resumed,List.reverse_cons,List.reverse_nil,
    List.nil_append,List.cons_append,List.map_cons,List.map_nil,List.flatMap_cons,deferred,
    forest,payload,valueTree,datumTree,count] at before ⊢
  all_goals
    by_cases h : t < s.nextToken <;> by_cases h' : t < s.nextToken + 1 <;>
      by_cases heq : t = s.nextToken <;>
      simp [occurrence, h, h', heq] at before ⊢ <;> omega

/-- Type-correct operands suffice for progress. Ownership conservation holds
at the very next state of the ordinary machine without executing a checker. -/
theorem primitive_progress_preservation (s : State) (sub : Subst)
    (ok : Accounted s) (types : Values m.program.globals args
      (p.interface.1.map (Ty.subst sub))) (input : s.operands = args.reverse.map Operand.value ++ stack)
    (work : s.work = .primitive p :: tail) :
    ∃ v next, Typed m.program.globals v (p.interface.2.subst sub) ∧
      transition m s = .ok (resumed s v next stack tail) ∧
      Accounted (resumed s v next stack tail) ∧ Prefix.PinnedStep s (resumed s v next stack tail) := by
  obtain ⟨v,k,app,typed⟩ := application_total p sub s.nextToken types
  exact ⟨v,k,typed,application_step s app input work,application_preserves s ok app input work,fun _ _ => rfl⟩

#print axioms primitive_progress_preservation
end Risp.Machine.Primitives
