import HandlerInputExample

/-!
The callback receives two strings. When the second runs out, the
first shrinks before a fresh read replaces the second. Even one
particular worker invocation can require arbitrarily many calls.
-/
namespace Risp.HandlerGroup.LexExample
open HandlerComposition (unfoldGroup direct)
open HandlerRecursion (Calls Total)
open HandlerWF (Follows)
open InputExample (tick copyText got mainKey line pending pending_bind atDef ne_empty
  shorter cutoff select_adaptive AllInputs)

def callback := IOFront.Ty.fnTy [.str, .str] .unit
def again : Expr := .fnVal "again" callback []

def worker : Defn := ⟨"walk", [.str, .str, callback], .unit,
  .branch (.op .equal 295 [.localVar 1, .lit (.str "")])
    (.branch (.op .equal 323 [.localVar 0, .lit (.str "")]) (.lit .unit)
      (.block [.perform 371 tick [copyText 390],
        .invoke callback (.localVar 2) [.op .tail 430 [.localVar 0], .op .readLine 446 []]]))
    (.block [.perform 478 tick [.op .concat 497 [.localVar 1, .lit (.str "")]],
      .invoke callback (.localVar 2) [.localVar 0, .op .tail 537 [.localVar 1]]]), []⟩

def forward : Defn := ⟨"again", [.str, .str], .unit,
  .call "walk" [] [.localVar 0, .localVar 1, again], []⟩

def entry : Defn := ⟨"main", [], .unit,
  .handle (.call "walk" [] [.op .readLine 668 [], .op .readLine 680 [], again])
    [.mk tick 797 [.op .print 755 [copyText 762]] (.lit .unit)
      [.op .eprint 823 [.localVar 0]] [] [(0,.str)]] .unit, []⟩

def program : Module := ⟨[worker,forward,entry], ["Tick.step"]⟩

#guard (do
    let forms ← HandlerExtension.readForms (include_str "../../examples/handler-lex.risp").toUTF8
    return reprStr (← read forms) == reprStr program : Except String Bool).toOption == some true

def solved := solveRows program entry
theorem solved_ok : solved.toOption.isSome = true := by decide +kernel
def solution : Solution program := solved.toOption.get solved_ok
theorem recovered : solveRows program entry = .ok solution := got _ solved_ok

def walkKey : Key := ("walk",[[], [], ["again"]])
def againKey : Key := ("again",[[], []])

theorem entry_id : solution.graph.startKey = mainKey := by decide +kernel
theorem worker_ready : walkKey ∈ solution.analysis.data.keys := by decide +kernel
theorem callback_ready : againKey ∈ solution.analysis.data.keys := by decide +kernel
theorem no_captures : solution.analysis.data.saved "again" = [] := by decide +kernel

private def walk (x y : String) : Instance := (walkKey,[.str x, .str y, .fnVal "again"])
private def relay (x y : String) : Instance := (againKey,[.str x, .str y])
private def result (t : DeepHandlers.Flow 0 0) :=
  DeepHandlers.bind t (fun a => .done ⟨a.value, .unit⟩)

section
variable (sol : Solution program)
  (ready : walkKey ∈ sol.analysis.data.keys)
  (forwardReady : againKey ∈ sol.analysis.data.keys)
  (saved : sol.analysis.data.saved "again" = [])

include forwardReady in
private theorem relay_eq (calls : Calls Instance) (x y : String) :
    direct calls 0 (sol.lexical (relay x y)) = result (calls (walk x y) 0) := by
  have found : program.functions.find? (·.name == againKey.1) = some forward := rfl
  unfold relay
  rw [atDef sol againKey forward _ _ found forwardReady (by rfl)]
  rfl

include ready saved in
private theorem consume_eq (calls : Calls Instance) (n : Nat) :
    direct calls 0 (sol.lexical (walk "" (line (n+1)))) =
      .request 478 "Tick.step" [.str (line (n+1))] (fun _ =>
        result (calls (relay "" (line n)) 0)) := by
  have found : program.functions.find? (·.name == walkKey.1) = some worker := rfl
  unfold walk
  rw [atDef sol walkKey worker _ _ found ready (by rfl)]
  simp only [worker, copyText, elaborate, arguments, sequence, direct, prim, DeepHandlers.bind,
    List.getElem?_cons_zero, List.getElem?_cons_succ, ne_empty, shorter, String.append_empty]
  have hit : "again" ∈ (flow sol.analysis.data (context walkKey.2) (.localVar 2)).value :=
    List.mem_cons_self
  have key : ("again", sol.analysis.data.saved "again" ++
      (flowList sol.analysis.data (context walkKey.2)
        [.localVar 0, .op .tail 537 [.localVar 1]]).map Uses.value) = againKey := by
    rw [saved]
    rfl
  simp only [dispatch, lexicalApply, lexicalClosure, Option.map_some, List.nil_append,
    dif_pos hit, direct, DeepHandlers.bind_bind, DeepHandlers.bind, tick]
  congr 1
  funext _
  rw [key]
  rfl

include ready saved in
private theorem reset_eq (calls : Calls Instance) :
    direct calls 0 (sol.lexical (walk (line 1) "")) =
      .request 371 "Tick.step" [.str (line 1)] (fun _ =>
        .ask .readLine (fun y => result (calls (relay "" y) 0)) (some 446)) := by
  have found : program.functions.find? (·.name == walkKey.1) = some worker := rfl
  unfold walk
  rw [atDef sol walkKey worker _ _ found ready (by rfl)]
  simp only [worker, copyText, elaborate, arguments, sequence, direct, prim, DeepHandlers.bind,
    List.getElem?_cons_zero, List.getElem?_cons_succ, beq_self_eq_true, ne_empty, shorter,
    String.append_empty]
  have hit : "again" ∈ (flow sol.analysis.data (context walkKey.2) (.localVar 2)).value :=
    List.mem_cons_self
  have key : ("again", sol.analysis.data.saved "again" ++
      (flowList sol.analysis.data (context walkKey.2)
        [.op .tail 430 [.localVar 0], .op .readLine 446 []]).map Uses.value) = againKey := by
    rw [saved]
    rfl
  simp only [dispatch, lexicalApply, lexicalClosure, Option.map_some, List.nil_append,
    dif_pos hit, direct, DeepHandlers.bind_bind, DeepHandlers.bind, tick]
  congr 1
  funext _
  congr 1
  funext _
  rw [key]
  rfl

include ready forwardReady saved in
private theorem preview (d : Nat) :
    unfoldGroup sol.lexical (d+d) (walk "" (line d)) 0 = pending 478 d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show d+1+(d+1) = d+d+1+1 by omega]
    simp only [unfoldGroup, consume_eq sol ready saved, relay_eq sol forwardReady, ih, result,
      pending_bind, pending]

end

/-- The proof obligation restricted to the two functions on the cycle.
No assumption about the initial reads in main is needed here. -/
def OnCycle (rel : Instance → Instance → Prop) : Prop :=
  ∀ i, i.1 = walkKey ∨ i.1 = againKey → Follows rel i (solution.lexical i)

/-- Send a cutoff on every edge outside a candidate relation. A proof of
Follows must also work in this particular environment. -/
private def probe (rel : Instance → Instance → Prop) [DecidableRel rel]
    (i : Instance) : Calls Instance :=
  fun j _ => if rel j i then .done ⟨.unit,.unit⟩ else .cutoff

section
variable {rel : Instance → Instance → Prop} [DecidableRel rel]

private theorem probe_ok (legal : OnCycle rel) (i : Instance)
    (member : i.1 = walkKey ∨ i.1 = againKey) :
    Total (direct (probe rel i) 0 (solution.lexical i)) := by
  refine (legal i member (probe rel i) (fun _ => probe rel i) ?_ 0).total
  intro j lt n
  simp only [probe, if_pos lt]
  exact .done

private theorem probe_edge {i j : Instance} (ok : Total (result (probe rel i j 0))) : rel j i := by
  by_cases h : rel j i
  · exact h
  · simp only [probe, if_neg h, result, DeepHandlers.bind, Total] at ok

private theorem back (legal : OnCycle rel) (n : Nat) :
    rel (walk "" (line n)) (relay "" (line n)) := by
  have h := probe_ok legal (relay "" (line n)) (.inr rfl)
  rw [relay_eq solution callback_ready] at h
  exact probe_edge h

private theorem step (legal : OnCycle rel) (n : Nat) :
    rel (relay "" (line n)) (walk "" (line (n+1))) := by
  have h := probe_ok legal (walk "" (line (n+1))) (.inl rfl)
  rw [consume_eq solution worker_ready no_captures] at h
  exact probe_edge (h .unit)

private theorem reset (legal : OnCycle rel) (n : Nat) :
    rel (relay "" (line n)) (walk (line 1) "") := by
  have h := probe_ok legal (walk (line 1) "") (.inl rfl)
  rw [reset_eq solution worker_ready no_captures] at h
  exact probe_edge (h .unit (line n))
end

/-- Even within the recursive component there is no decreasing natural
number on call instances. On x = "x", y = "", a single reset may lead
to an arbitrarily long chain on x = "". -/
theorem no_nat_rank (rank : Instance → Nat) :
    ¬OnCycle (fun j i => rank j < rank i) := by
  intro legal
  have lower (n : Nat) : n < rank (relay "" (line n)) := by
    induction n with
    | zero => exact Nat.lt_of_le_of_lt (Nat.zero_le _) (back legal 0)
    | succ n ih => exact Nat.lt_trans (Nat.lt_of_le_of_lt ih (step legal n)) (back legal (n+1))
  let n := rank (walk (line 1) "")
  exact Nat.lt_asymm (lower n) (reset legal n)

open InputRank (Rank Earlier score measures)

private theorem asymmetric {r : Rank} (i j : Instance) :
    Earlier r i j → Earlier r j i → False := by
  induction i using (InputRank.wf r).induction generalizing j with
  | h i ih => exact fun ij ji => ih j ji i ji ij

/-- A single argument slot cannot distinguish ("","") from both
("","x") and ("x",""). Each of those pairs must be distinguished
to orient the call to the callback and its return edge. -/
theorem needs_two_slots (r : Rank) (ok : OnCycle (Earlier r)) :
    2 ≤ (r.slots "walk").length := by
  have diff (x y : String) (edge : Earlier r (relay "" "") (walk x y)) :
      score r (walk "" "") ≠ score r (walk x y) := by
    intro eq
    have low : Earlier r (walk "" "") (relay "" "") := back ok 0
    unfold Earlier at edge
    rw [← eq] at edge
    exact asymmetric _ _ low edge
  have y := diff "" (line 1) (step ok 0)
  have x := diff (line 1) "" (reset ok 0)
  cases hs : r.slots "walk" with
  | nil => exact False.elim (x (by simp only [score, walk, walkKey, hs, measures, List.map_nil]))
  | cons k ks =>
    cases ks with
    | cons => simp
    | nil =>
      simp only [score, walk, walkKey, hs, measures, List.map_cons, List.map_nil,
        Rank.pick, List.length_cons, List.length_nil] at x y
      by_cases hit : r.arity "walk" ≤ 3 + k
      · cases h : 3 + k - r.arity "walk" with
        | zero => exact False.elim (y (by simp only [if_pos hit, h, List.getElem?_cons_zero]))
        | succ n => exact False.elim (x (by simp only [if_pos hit, h, List.getElem?_cons_succ]))
      · exact False.elim (x (by simp only [if_neg hit]))

/-- A preview with 2d + 1 calls cannot finish the main entry on a
pair of inputs x = "" and y of length d. After main and d callback
cycles the next invocation still has to test for the empty string. -/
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
      [.op .readLine 668 [], .op .readLine 680 [], .fnVal "again" callback []] = walkKey := rfl
  simp only [entry, scope, again, elaborate, arguments, prim, direct, DeepHandlers.bind,
    key, HandlerComposition.lexical, Total] at all
  have bad := all "" (line d)
  have visible := preview sol walkReady forwardReady saved d
  unfold walk at visible
  simp only [visible, pending_bind] at bad
  exact cutoff 478 755 d rfl (fun _ => ⟨_, rfl⟩) bad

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

/-- The checker selects the outer string first, preserving the
same ordered pair on both sides of the callback boundary. -/
theorem inferred_cycle :
    ∃ r, InputRank.propose program solution.analysis.data = some r ∧ OnCycle (Earlier r) ∧
      r.level "walk" = r.level "again" ∧ r.slots "walk" = [0,1] ∧ r.slots "again" = [0,1] ∧
      r.phase "walk" < r.phase "again" := by
  have ok : (InputRank.propose program solution.analysis.data).any (fun r =>
      decide (r.level "walk" = r.level "again" ∧ r.slots "walk" = [0,1] ∧ r.slots "again" = [0,1] ∧
        r.phase "walk" < r.phase "again")) := by decide +kernel
  cases h : InputRank.propose program solution.analysis.data with
  | none => rw [h] at ok; contradiction
  | some r =>
    rw [h] at ok
    exact ⟨r, rfl, fun i _ => (InputRank.propose_sound solution h).2 i, of_decide_eq_true ok⟩

theorem inferred : (InputRank.complete solution []).isSome = true := by decide +kernel

theorem automatic_selects_adaptive :
    ∃ p, automatic solution.family [] = some (.adaptive p) :=
  select_adaptive _ inferred no_fixed_certificate

theorem for_every_input : AllInputs solution.family :=
  .of_adaptive automatic_selects_adaptive

#print axioms recovered
#print axioms no_nat_rank
#print axioms needs_two_slots
#print axioms inferred_cycle
#print axioms no_uniform_depth
#print axioms automatic_selects_adaptive
#print axioms for_every_input

end Risp.HandlerGroup.LexExample
