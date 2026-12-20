import HandlerInputExample

/-! Two calls per character. The only strictly shortening edge is
the invocation of the callback supplied to `walk`. The callback passes
its argument unchanged when it calls `walk` again. -/
namespace Risp.HandlerGroup.IndirectExample
open HandlerComposition (unfoldGroup direct)
open HandlerRecursion (Total)
open InputExample (tick copyText got mainKey line pending pending_bind atDef ne_empty
  shorter cutoff select_adaptive AllInputs)

def callback := IOFront.Ty.fnTy [.str] .unit
def again : Expr := .fnVal "again" callback []

def worker : Defn := ⟨"walk", [.str, callback], .unit,
  .branch (.op .equal 228 [.localVar 0, .lit (.str "")]) (.lit .unit)
    (.block [.perform 272 tick [copyText 291],
      .invoke callback (.localVar 1) [.op .tail 329 [.localVar 0]]]), []⟩

def forward : Defn := ⟨"again", [.str], .unit, .call "walk" [] [.localVar 0, again], []⟩

def entry : Defn := ⟨"main", [], .unit,
  .handle (.call "walk" [] [.op .readLine 447 [], again])
    [.mk tick 564 [.op .print 522 [copyText 529]] (.lit .unit)
      [.op .eprint 590 [.localVar 0]] [] [(0,.str)]] .unit, []⟩

def program : Module := ⟨[worker,forward,entry], ["Tick.step"]⟩

#guard (do
    let forms ← HandlerExtension.readForms (include_str "../../examples/handler-indirect-tail.risp").toUTF8
    return reprStr (← read forms) == reprStr program : Except String Bool).toOption == some true

def solved := solveRows program entry
theorem solved_ok : solved.toOption.isSome = true := by decide +kernel
def solution : Solution program := solved.toOption.get solved_ok
theorem recovered : solveRows program entry = .ok solution := got _ solved_ok

def walkKey : Key := ("walk",[[], ["again"]])
def againKey : Key := ("again",[[]])

theorem entry_id : solution.graph.startKey = mainKey := by decide +kernel
theorem worker_ready : walkKey ∈ solution.analysis.data.keys := by decide +kernel
theorem callback_ready : againKey ∈ solution.analysis.data.keys := by decide +kernel
theorem no_captures : solution.analysis.data.saved "again" = [] := by decide +kernel

private theorem walk (sol : Solution program)
    (ready : walkKey ∈ sol.analysis.data.keys) (forwardReady : againKey ∈ sol.analysis.data.keys)
    (saved : sol.analysis.data.saved "again" = []) (d : Nat) :
    unfoldGroup sol.lexical (d+d) (walkKey,[.str (line d), .fnVal "again"]) 0 =
      pending 272 d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have found : program.functions.find? (·.name == walkKey.1) = some worker := rfl
    rw [show d+1+(d+1) = d+d+1+1 by omega]
    simp only [unfoldGroup]
    rw [atDef sol walkKey worker _ _ found ready (by rfl)]
    simp only [worker, copyText, elaborate, arguments, sequence, direct, prim, DeepHandlers.bind,
      List.getElem?_cons_zero, List.getElem?_cons_succ, ne_empty, shorter, String.append_empty]
    have hit : "again" ∈ (flow sol.analysis.data (context walkKey.2) (.localVar 1)).value :=
      List.mem_cons_self
    have key : ("again", sol.analysis.data.saved "again" ++
        (flowList sol.analysis.data (context walkKey.2)
          [.op .tail 329 [.localVar 0]]).map Uses.value) = againKey := by
      rw [saved]
      rfl
    simp only [dispatch, lexicalApply, lexicalClosure, Option.map_some, List.nil_append,
      dif_pos hit, direct]
    have found' : program.functions.find? (·.name == againKey.1) = some forward := rfl
    simp only [pending, tick]
    congr 1
    funext _
    rw [key, atDef sol againKey forward _ _ found' forwardReady (by rfl)]
    have back : directKey sol.analysis.data (context againKey.2) "walk"
        [.localVar 0, .fnVal "again" callback []] = walkKey := rfl
    simp only [forward, elaborate, arguments, direct, DeepHandlers.bind,
      List.getElem?_cons_zero, back, again, ih, pending_bind]

/-- A preview with 2d + 1 calls cannot finish the main entry on an
input of d characters. After main and d complete callback cycles the
next invocation of the worker still needs to test for the empty line. -/
private theorem cutoff_main (sol : Solution program)
    (mainReady : mainKey ∈ sol.analysis.data.keys)
    (walkReady : walkKey ∈ sol.analysis.data.keys)
    (forwardReady : againKey ∈ sol.analysis.data.keys)
    (saved : sol.analysis.data.saved "again" = []) (d : Nat) :
    ¬Total (unfoldGroup sol.lexical (d+d+1) (mainKey,[]) 0) := by
  have found : program.functions.find? (·.name == mainKey.1) = some entry := rfl
  simp only [unfoldGroup]
  rw [atDef sol mainKey entry _ _ found mainReady (by rfl)]
  intro all
  have key : directKey sol.analysis.data (context mainKey.2) "walk"
      [.op .readLine 447 [], .fnVal "again" callback []] = walkKey := rfl
  simp only [entry, scope, again, elaborate, arguments, prim, direct, DeepHandlers.bind,
    key, HandlerComposition.lexical, Total] at all
  have bad := all (line d)
  simp only [walk sol walkReady forwardReady saved d, pending_bind] at bad
  exact cutoff 272 522 d rfl (fun _ => ⟨_, rfl⟩) bad

/-- A total preview would be preserved at all larger depths. Pick one
that still cuts off for a sufficiently long input line. -/
theorem no_uniform_depth (d : Nat) :
    ¬Total (solution.family.source [] d) := by
  intro done
  have stable := total_fixed (solution.family.refines [] d (d+d+1) (by omega)) done
  have bad : Total (solution.family.source [] (d+d+1)) := stable.symm ▸ done
  have hit := solution.analysis.start
  change Total (unfoldGroup solution.lexical (d+d+1) (solution.graph.startKey,[]) 0) at bad
  rw [entry_id] at hit bad
  exact cutoff_main solution hit worker_ready callback_ready no_captures d bad

theorem no_fixed_certificate (d : Nat) : ¬ Evidence solution.family [] d :=
  fun h => no_uniform_depth d (certified_guard_free solution.family [] d h).1.total

/-- The checker places both functions at the same call level. It
chooses the string slot in each and gives the forwarding callback the
higher phase, allowing it to pass the string unchanged. -/
theorem inferred_cycle :
    ∃ r, InputRank.propose program solution.analysis.data = some r ∧
      r.level "walk" = r.level "again" ∧ r.slots "walk" = [0] ∧ r.slots "again" = [0] ∧
      r.phase "walk" < r.phase "again" := by
  have ok : (InputRank.propose program solution.analysis.data).any (fun r =>
      decide (r.level "walk" = r.level "again" ∧ r.slots "walk" = [0] ∧ r.slots "again" = [0] ∧
        r.phase "walk" < r.phase "again")) := by decide +kernel
  cases h : InputRank.propose program solution.analysis.data with
  | none => rw [h] at ok; contradiction
  | some r =>
    rw [h] at ok
    exact ⟨r, rfl, of_decide_eq_true ok⟩

theorem inferred : (InputRank.complete solution []).isSome = true := by decide +kernel

theorem automatic_selects_adaptive :
    ∃ p, automatic solution.family [] = some (.adaptive p) :=
  select_adaptive _ inferred no_fixed_certificate

theorem for_every_input : AllInputs solution.family :=
  .of_adaptive automatic_selects_adaptive

#print axioms recovered
#print axioms inferred_cycle
#print axioms no_uniform_depth
#print axioms automatic_selects_adaptive
#print axioms for_every_input

end Risp.HandlerGroup.IndirectExample
