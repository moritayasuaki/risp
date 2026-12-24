import HandlerGroupRead
import HandlerGroupRender
import HandlerStringEval

/-! Only closed entry points can be selected. Open definitions remain
available to recursive callers inside the appropriate handler. -/
namespace Risp.HandlerGroup
open HandlerExtension (CheckedModule Entry Family)
open EffectHandlers (Row Label Closed)
open IOCompiler (Val)

/-- Keep the existing two-string entry API for legacy clients. The family
is the full semantics, accepting typed argument vectors at every depth.
Invalid arities and types are failures at function entry. -/
private def legacyArgs (params : List IOFront.Ty) (x y : String) : List Val :=
  match params with
  | [] => []
  | [_] => [.str x]
  | _ => [.str x,.str y]

private def entry (d : Defn) (f : Family row) (h : Closed row) : Entry where
  name := d.name
  takesArgument := !d.params.isEmpty
  source x y :=
    let args := legacyArgs d.params x y
    f.source args ((f.derive args).getD 0)
  program x y :=
    let args := legacyArgs d.params x y
    f.program args ((f.derive args).getD 0)
  correspondence _ _ := f.correct _ _
  row := row
  admits _ _ := f.admits _ _
  closed := h
  family := some f

private def hostOnly : Label → Bool
  | .host _ => true
  | .operation _ => false

private theorem closed {r : Row} (ok : r.all hostOnly = true) : Closed r := by
  intro key mem
  exact Bool.false_ne_true (List.all_eq_true.mp ok _ mem)

def Solution.asEntry {m : Module} (sol : Solution m) (h : Closed sol.row) :=
  entry sol.graph.root sol.family h

private def exportEntry {m : Module} (sol : Solution m) : Option Entry :=
  if h : sol.row.all hostOnly = true then
    some (sol.asEntry (closed h))
  else none

private def assemble (m : Module) (solutions : List (Solution m)) : Except String CheckedModule :=
  if solutions.any (fun sol => sol.graph.root.name == "main" &&
      !sol.row.all hostOnly) then
    .error "unhandled operation in recursive main"
  else
    let entries := solutions.filterMap exportEntry
    if entries.isEmpty then .error "unhandled operation in every recursive entry"
    else .ok ⟨entries, fun kind => render kind m⟩

/-- A polymorphic definition needs type arguments. Export a concrete wrapper
to run it, while keeping the generic body available to the call graph. -/
private def roots (m : Module) := m.defs.filter (·.generics.isEmpty)

def prepare (forms : List IOReader.Tree) : Except String CheckedModule := do
  let m ← read forms
  assemble m (← (roots m).mapM (solveRows m))

/-- Recover the parsed bodies and per-entry solution used for both the
renderer and executable semantics. No callback graph is supplied by Rust. -/
theorem provenance {forms checked} (ok : prepare forms = .ok checked)
    {e : Entry} (mem : e ∈ checked.entries) :
    ∃ (m : Module) (sol : Solution m) (closedRow : Closed sol.row),
      read forms = .ok m ∧ checked.render = (fun kind => render kind m) ∧
      e = sol.asEntry closedRow := by
  cases parsed : read forms with
  | error => simp [prepare, parsed, bind, Except.bind] at ok
  | ok m =>
    cases solved : (roots m).mapM (solveRows m) with
    | error => simp [prepare, parsed, solved, bind, Except.bind] at ok
    | ok sol =>
      simp only [prepare, parsed, solved, bind, Except.bind, assemble] at ok
      split at ok
      · contradiction
      · split at ok
        · contradiction
        · cases ok
          obtain ⟨solution, _, eq⟩ := List.mem_filterMap.mp mem
          simp only [exportEntry] at eq
          split at eq
          · cases eq
            exact ⟨m,solution,_,rfl,rfl,rfl⟩
          · contradiction

/-- No entry of the recursive grammar is limited to the legacy preview. -/
theorem prepared {forms checked} (ok : prepare forms = .ok checked)
    {e : Entry} (mem : e ∈ checked.entries) : e.family.isSome = true := by
  obtain ⟨_,_,_,_,_,rfl⟩ := provenance ok mem
  rfl

#print axioms provenance
#print axioms prepared
end Risp.HandlerGroup
