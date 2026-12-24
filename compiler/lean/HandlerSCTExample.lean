import HandlerInputExample

/-!
The worker swaps its arguments and shortens the one moving to the
second slot. Neither argument has to get smaller on each call.
-/
namespace Risp.HandlerGroup.SCTExample
open HandlerComposition (unfoldGroup direct)
open HandlerRecursion (Calls Total)
open HandlerWF (Follows)
open InputExample (tick copyText got mainKey line atDef ne_empty shorter
  select_adaptive AllInputs)

def callback := IOFront.Ty.fnTy [.str, .str] .unit
def again : Expr := .fnVal "again" callback []

def worker : Defn := ⟨"walk", [.str, .str, callback], .unit,
  .branch (.op .equal 250 [.localVar 0, .lit (.str "")]) (.lit .unit)
    (.block [.perform 294 tick [copyText 313],
      .invoke callback (.localVar 2) [.localVar 1, .op .tail 353 [.localVar 0]]]), []⟩

def forward : Defn := ⟨"again", [.str, .str], .unit,
  .call "walk" [] [.localVar 0, .localVar 1, again], []⟩

def entry : Defn := ⟨"main", [], .unit,
  .handle (.call "walk" [] [.op .readLine 484 [], .op .readLine 496 [], again])
    [.mk tick 613 [.op .print 571 [copyText 578]] (.lit .unit)
      [.op .eprint 639 [.localVar 0]] [] [(0,.str)]] .unit, []⟩

def program : Module := ⟨[worker,forward,entry], ["Tick.step"]⟩

#guard (do
    let forms ← HandlerExtension.readForms (include_str "../../examples/handler-sct.risp").toUTF8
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
private theorem consume_eq (calls : Calls Instance) (n : Nat) (y : String) :
    direct calls 0 (sol.lexical (walk (line (n+1)) y)) =
      .request 294 "Tick.step" [.str (line (n+1))] (fun _ =>
        result (calls (relay y (line n)) 0)) := by
  have found : program.functions.find? (·.name == walkKey.1) = some worker := rfl
  unfold walk
  rw [atDef sol walkKey worker _ _ found ready (by rfl)]
  simp only [worker, copyText, elaborate, arguments, sequence, direct, prim, DeepHandlers.bind,
    List.getElem?_cons_zero, List.getElem?_cons_succ, ne_empty, shorter, String.append_empty]
  have hit : "again" ∈ (flow sol.analysis.data (context walkKey.2) (.localVar 2)).value :=
    List.mem_cons_self
  have key : ("again", sol.analysis.data.saved "again" ++
      (flowList sol.analysis.data (context walkKey.2)
        [.localVar 1, .op .tail 353 [.localVar 0]]).map Uses.value) = againKey := by
    rw [saved]
    rfl
  simp only [dispatch, lexicalApply, lexicalClosure, Option.map_some, List.nil_append,
    dif_pos hit, direct, DeepHandlers.bind_bind, DeepHandlers.bind, tick]
  congr 1
  funext _
  rw [key]
  rfl

end

theorem no_proposal : (InputRank.propose program solution.analysis.data).isSome = false := by
  decide +kernel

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

private theorem back (legal : OnCycle rel) (x y : String) :
    rel (walk x y) (relay x y) := by
  have h := probe_ok legal (relay x y) (.inr rfl)
  rw [relay_eq solution callback_ready] at h
  exact probe_edge h

private theorem step (legal : OnCycle rel) (n : Nat) (y : String) :
    rel (relay y (line n)) (walk (line (n+1)) y) := by
  have h := probe_ok legal (walk (line (n+1)) y) (.inl rfl)
  rw [consume_eq solution worker_ready no_captures] at h
  exact probe_edge (h .unit)

end

open InputRank (Rank Earlier score measures TupleLT)

private theorem parts {a b : Nat} {xs ys : List Nat}
    (h : Prod.Lex (· < ·) TupleLT (a,xs) (b,ys)) :
    a < b ∨ a = b ∧ xs < ys := by
  cases h with
  | left _ _ low => exact .inl low
  | right _ small => exact .inr ⟨rfl, small.2⟩

/-- On returning to the worker the level is unchanged. The tuple of
argument sizes followed by the phase must have strictly decreased. -/
private theorem cycle {r : Rank} (ok : OnCycle (Earlier r)) (n : Nat) (y : String) :
    measures r (walk y (line n)) (r.slots "walk") <
    measures r (walk (line (n+1)) y) (r.slots "walk") := by
  classical
  have first := step ok n y
  have second := back ok y (line n)
  simp only [Earlier, score, walk, relay, walkKey, againKey] at first second
  rcases parts first with lower | ⟨same,lt⟩ <;>
    rcases parts second with lower' | ⟨same',lt'⟩
  · omega
  · omega
  · omega
  · exact List.lt_trans lt' lt

/-- The transitions (1,2) ↦ (2,0) and (2,0) ↦ (0,1) force
opposite choices of first coordinate. Any other position is constant.
This argument even allows repeated and out-of-range slots. -/
theorem no_fixed_order (r : Rank) : ¬ OnCycle (Earlier r) := by
  intro ok
  have xy := cycle ok 0 (line 2)
  have yx := cycle ok 1 (line 0)
  generalize r.slots "walk" = slots at xy yx
  induction slots with
  | nil => simp [measures, walk] at xy
  | cons k ks ih =>
    simp only [measures, List.map_cons, List.cons_append, walk, walkKey,
      Rank.pick, List.length_cons, List.length_nil] at xy yx
    by_cases hit : r.arity "walk" ≤ 3 + k
    · simp only [if_pos hit] at xy yx
      cases pos : 3 + k - r.arity "walk" with
      | zero =>
        simp only [pos, List.cons_lt_cons_iff] at xy
        exact (by decide : ¬ (2 < 1 ∨ 2 = 1)) (xy.imp_right And.left)
      | succ j =>
        cases j with
        | zero =>
          simp only [pos, List.cons_lt_cons_iff] at yx
          exact (by decide : ¬ (1 < 0 ∨ 1 = 0)) (yx.imp_right And.left)
        | succ j =>
          simp only [pos, List.getElem?_cons_succ, List.cons_lt_cons_self] at xy yx
          exact ih xy yx
    · simp only [if_neg hit, List.cons_lt_cons_self] at xy yx
      exact ih xy yx

/-- Equal input lines of length d generate two requests per suffix.
The preview stops before the base case. -/
private def pending : Nat → DeepHandlers.Flow 0 0
  | 0 => .cutoff
  | n+1 => .request 294 "Tick.step" [.str (line (n+1))] (fun _ =>
      .request 294 "Tick.step" [.str (line (n+1))] (fun _ => pending n))

private theorem pending_bind (d : Nat) (k : DeepHandlers.Answer → DeepHandlers.Flow 0 0) :
    DeepHandlers.bind (pending d) k = pending d := by
  induction d <;> simp_all [pending,DeepHandlers.bind]

private theorem preview (sol : Solution program) (ready : walkKey ∈ sol.analysis.data.keys)
    (forwardReady : againKey ∈ sol.analysis.data.keys)
    (saved : sol.analysis.data.saved "again" = []) (d : Nat) :
    unfoldGroup sol.lexical (4*d) (walk (line d) (line d)) 0 = pending d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [show 4*(d+1) = 4*d+1+1+1+1 by omega]
    simp only [unfoldGroup, consume_eq sol ready saved, relay_eq sol forwardReady, ih,
      result, DeepHandlers.bind, pending_bind, pending]

private theorem cutoff (output d : Nat)
    {sel : EffectHandlers.Select}
    {pre : String → List IOCompiler.Val → (n : Nat) → DeepHandlers.Flow (n+1) (n+1)}
    {reply : String → List IOCompiler.Val → IOCompiler.Val → Nat × IOCompiler.Val}
    {post : String → List IOCompiler.Val → IOCompiler.Val → IOCompiler.Val → DeepHandlers.Flow 0 0}
    {ret : DeepHandlers.Answer → DeepHandlers.Flow 0 0}
    (hit : sel "Tick.step" = true)
    (start : ∀ s, ∃ a, pre "Tick.step" [.str s] 0 =
      .ask (.print (s ++ "")) (fun _ => .done a) (some output))
    (complete : Total (DeepHandlers.bind
      (HandlerComposition.lexical sel pre reply post (pending d)) ret)) : False := by
  induction d generalizing ret with
  | zero => exact complete
  | succ d ih =>
    obtain ⟨answer, eq⟩ := start (line (d+1))
    simp only [pending, HandlerComposition.lexical, hit, ↓reduceIte, eq,
      DeepHandlers.bind, Total, DeepHandlers.bind_bind] at complete
    exact ih (complete () ())

private theorem cutoff_main (sol : Solution program)
    (mainReady : mainKey ∈ sol.analysis.data.keys)
    (walkReady : walkKey ∈ sol.analysis.data.keys)
    (forwardReady : againKey ∈ sol.analysis.data.keys)
    (saved : sol.analysis.data.saved "again" = []) (d : Nat) :
    ¬Total (unfoldGroup sol.lexical (4*d+1) (mainKey,[]) 0) := by
  have found : program.functions.find? (·.name == mainKey.1) = some entry := rfl
  simp only [unfoldGroup]
  rw [atDef sol mainKey entry _ _ found mainReady (by rfl)]
  intro all
  have key : directKey sol.analysis.data (context mainKey.2) "walk"
      [.op .readLine 484 [], .op .readLine 496 [], .fnVal "again" callback []] = walkKey := rfl
  simp only [entry, scope, again, elaborate, arguments, prim, direct, DeepHandlers.bind,
    key, HandlerComposition.lexical, Total] at all
  have bad := all (line d) (line d)
  have visible := preview sol walkReady forwardReady saved d
  unfold walk at visible
  simp only [visible, pending_bind] at bad
  exact cutoff 571 d rfl (fun _ => ⟨_, rfl⟩) bad

/-- A total preview would be preserved at all larger depths. Pick one
that still cuts off for a sufficiently long input line. -/
theorem no_uniform_depth (d : Nat) :
    ¬Total (solution.family.source [] d) := by
  intro done
  have stable := total_fixed (solution.family.refines [] d (4*d+1) (by omega)) done
  have bad : Total (solution.family.source [] (4*d+1)) := stable.symm ▸ done
  have hit := solution.analysis.start
  change Total (unfoldGroup solution.lexical (4*d+1) (solution.graph.startKey,[]) 0) at bad
  rw [entry_id] at hit bad
  exact cutoff_main solution hit worker_ready callback_ready no_captures d bad

theorem no_fixed_certificate (d : Nat) : ¬ Evidence solution.family [] d :=
  fun h => no_uniform_depth d (certified_guard_free solution.family [] d h).1.total

open SizeChange (Graph compose)
open SizeChange.ROBDD.Exact.Certificate (Member)

/-- One trip through the callback swaps the strings and shortens the
one moving to the second slot. The third argument is a function. -/
def swap : Graph := ⟨"walk", "walk", [some (1,false), some (0,true), none]⟩

/-- Two trips shrink both strings in place. -/
def shrink : Graph := ⟨"walk", "walk", [some (0,true), some (1,true), none]⟩

theorem no_diagonal (i : Nat) : swap.arcs[i]? ≠ some (some (i,true)) := by
  match i with
  | 0 | 1 | 2 | _+3 => simp [swap]

theorem pair_descent : compose swap swap = shrink ∧ compose shrink shrink = shrink ∧
    SizeChange.passes shrink = true := by
  decide +kernel

/-- The actual inferred closure contains both graphs. In particular
the checker did not assume a strict diagonal on every single trip. -/
theorem inferred_graphs :
    ∃ gs, SizeChange.propose program solution.analysis.data = some gs ∧
      Member gs swap ∧ Member gs shrink := by
  -- Reduce the small concrete frontier in the kernel. Its paths
  -- characterize the ROBDD without evaluating hash maps in the kernel.
  let base := SizeChange.graphs program solution.analysis.data
  let edges := SizeChange.ROBDD.generators base
  have checked : SizeChange.checksEdges program solution.analysis.data base = true := by
    decide +kernel
  have ok : (SizeChange.Frontier.run edges).outcome.any
      (fun gs => decide (swap ∈ gs ∧ shrink ∈ gs)) = true := by decide +kernel
  obtain ⟨paths,run,both⟩ : ∃ paths, (SizeChange.Frontier.run edges).outcome = some paths ∧
      (swap ∈ paths ∧ shrink ∈ paths) := by
    cases run : (SizeChange.Frontier.run edges).outcome with
    | none => rw [run] at ok; contradiction
    | some paths =>
      rw [run] at ok
      exact ⟨paths,rfl,of_decide_eq_true ok⟩
  have success : (SizeChange.ROBDD.Exact.optimize base).isSome = true := by
    rw [SizeChange.ROBDD.Exact.optimize_eq,← SizeChange.ROBDD.generators_eq,
        ← SizeChange.Frontier.verdict,run]
    rfl
  obtain ⟨s,found⟩ := Option.isSome_iff_exists.mp success
  have same (g : Graph) : g ∈ paths ↔ Member s g :=
    (SizeChange.Frontier.result_mem run g).trans (SizeChange.ROBDD.Exact.result found g).symm
  refine ⟨s,?_,(same _).mp both.1,(same _).mp both.2⟩
  exact (if_pos checked).trans found

/-- This relation covers the same cycle for which no fixed argument
order works. -/
theorem inferred_cycle : OnCycle (SizeChange.Descent program solution.analysis.data) := by
  obtain ⟨_,found,_⟩ := inferred_graphs
  exact fun i _ => (SizeChange.propose_sound solution found).2 i

theorem inferred : (InputRank.complete solution []).isSome = true := by
  obtain ⟨_,found,_⟩ := inferred_graphs
  unfold InputRank.complete
  split
  · rfl
  · split
    · simp_all
    · rfl

theorem automatic_selects_adaptive :
    ∃ p, automatic solution.family [] = some (.adaptive p) :=
  select_adaptive _ inferred no_fixed_certificate

theorem for_every_input : AllInputs solution.family :=
  .of_adaptive automatic_selects_adaptive

#print axioms recovered
#print axioms no_proposal
#print axioms no_fixed_order
#print axioms no_uniform_depth
#print axioms no_diagonal
#print axioms pair_descent
#print axioms inferred_graphs
#print axioms inferred_cycle
#print axioms automatic_selects_adaptive
#print axioms for_every_input

end Risp.HandlerGroup.SCTExample
