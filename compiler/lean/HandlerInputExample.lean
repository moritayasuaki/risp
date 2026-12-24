import HandlerInputCheck

/-! An unbounded sequence of handled operations on the characters of a line.
The worker removes one Unicode scalar at each step. -/
namespace Risp.HandlerGroup.InputExample
open HandlerComposition (unfoldGroup direct)
open HandlerRecursion (Total)

def tick : Operation := ⟨"Tick.step", [.str], .unit⟩
def copyText (site : Nat) : Expr := .op .concat site [.localVar 0, .lit (.str "")]

def worker : Defn := ⟨"walk", [.str], .unit,
  .branch (.op .equal 204 [.localVar 0, .lit (.str "")]) (.lit .unit)
    (.block [.perform 248 tick [copyText 267],
      .call "walk" [] [.op .tail 301 [.localVar 0]]]), []⟩

def entry : Defn := ⟨"main", [], .unit,
  .handle (.call "walk" [] [.op .readLine 359 []])
    [.mk tick 461 [.op .print 419 [copyText 426]] (.lit .unit)
      [.op .eprint 487 [.localVar 0]] [] [(0,.str)]] .unit, []⟩

def program : Module := ⟨[worker,entry], ["Tick.step"]⟩

-- Check the source fixture against the term used by the kernel proof.
#guard (do
    let forms ← HandlerExtension.readForms (include_str "../../examples/handler-line-tail.risp").toUTF8
    return reprStr (← read forms) == reprStr program : Except String Bool).toOption == some true

def solved := solveRows program entry

theorem solved_ok : solved.toOption.isSome = true := by decide +kernel

def solution : Solution program := solved.toOption.get solved_ok

theorem got {α} (e : Except String α) (ok : e.toOption.isSome = true) :
    e = .ok (e.toOption.get ok) := by
  cases e
  · contradiction
  · rfl

theorem recovered : solveRows program entry = .ok solution := got _ solved_ok

def walkKey : Key := ("walk",[[]])
def mainKey : Key := ("main",[])

theorem entry_id : solution.graph.startKey = mainKey := by decide +kernel
theorem worker_ready : walkKey ∈ solution.analysis.data.keys := by decide +kernel

def line (n : Nat) := String.ofList (List.replicate n 'x')

/-- A worker which has processed exactly the visible suffixes, then exhausted
its preview. The next recursive call returns no value to its caller. -/
def pending (site : Nat) : Nat → DeepHandlers.Flow 0 0
  | 0 => .cutoff
  | n+1 => .request site "Tick.step" [.str (line (n+1))] (fun _ => pending site n)

theorem pending_bind (site d : Nat) (k : DeepHandlers.Answer → DeepHandlers.Flow 0 0) :
    DeepHandlers.bind (pending site d) k = pending site d := by
  induction d <;> simp_all [pending,DeepHandlers.bind]

theorem atDef {m : Module} (sol : Solution m) (k : Key) (d : Defn)
    (vs : List IOCompiler.Val) (calls : HandlerRecursion.Calls Instance)
    (found : m.functions.find? (·.name == k.1) = some d)
    (ready : k ∈ sol.analysis.data.keys) (typed : accepts d.params vs) :
    direct calls 0 (sol.lexical (k,vs)) =
      direct calls 0 (elaborate sol.analysis.data (context k.2) lexicalApply sol.rows
        (fun i => vs[i]?) d.body) := by
  unfold Solution.lexical Solution.withResolver
  dsimp only
  split
  · simp_all
  · rename_i e lookup
    have same : e = d := Option.some.inj (lookup.symm.trans found)
    subst e
    simp only [dif_pos ready, if_pos typed, direct]

theorem ne_empty (d : Nat) : (line (d+1) == "") = false := by
  simp [line, String.ofList_eq_empty_iff]

theorem shorter (d : Nat) : stringTail (line (d+1)) = line d := by
  simp [line, stringTail, List.replicate_succ]

private theorem walk (sol : Solution program) (ready : walkKey ∈ sol.analysis.data.keys)
    (d : Nat) : unfoldGroup sol.lexical d (walkKey,[.str (line d)]) 0 = pending 248 d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    have found : program.functions.find? (·.name == walkKey.1) = some worker := rfl
    simp only [unfoldGroup]
    rw [atDef sol walkKey worker _ _ found ready (by rfl)]
    simp only [worker, copyText, elaborate, arguments, sequence, direct, prim, DeepHandlers.bind,
      List.getElem?_cons_zero, ne_empty, shorter, String.append_empty]
    have key : directKey sol.analysis.data (context walkKey.2) "walk"
        [.op .tail 301 [.localVar 0]] = walkKey := rfl
    simp only [key, ih, pending_bind, pending, tick]

/-- A handler which prints and resumes before running its deferred action
preserves the cutoff, independently of the contents of that action. -/
theorem cutoff (site output d : Nat)
    {sel : EffectHandlers.Select}
    {pre : String → List IOCompiler.Val → (n : Nat) → DeepHandlers.Flow (n+1) (n+1)}
    {reply : String → List IOCompiler.Val → IOCompiler.Val → Nat × IOCompiler.Val}
    {post : String → List IOCompiler.Val → IOCompiler.Val → IOCompiler.Val → DeepHandlers.Flow 0 0}
    {ret : DeepHandlers.Answer → DeepHandlers.Flow 0 0}
    (hit : sel "Tick.step" = true)
    (start : ∀ s, ∃ a, pre "Tick.step" [.str s] 0 =
      .ask (.print (s ++ "")) (fun _ => .done a) (some output))
    (complete : Total (DeepHandlers.bind
      (HandlerComposition.lexical sel pre reply post (pending site d)) ret)) : False := by
  induction d generalizing ret with
  | zero => exact complete
  | succ d ih =>
    obtain ⟨answer, eq⟩ := start (line (d+1))
    simp only [pending, HandlerComposition.lexical, hit, ↓reduceIte, eq,
      DeepHandlers.bind, Total, DeepHandlers.bind_bind] at complete
    exact ih (complete ())

theorem unbounded (sol : Solution program)
    (mainReady : mainKey ∈ sol.analysis.data.keys)
    (walkReady : walkKey ∈ sol.analysis.data.keys)
    (d : Nat) :
    ¬ Total (unfoldGroup sol.lexical d (mainKey,[]) 0) := by
  cases d with
  | zero => exact fun h => h
  | succ d =>
    have found : program.functions.find? (·.name == mainKey.1) = some entry := rfl
    simp only [unfoldGroup]
    rw [atDef sol mainKey entry _ _ found mainReady (by rfl)]
    intro all
    have key : directKey sol.analysis.data (context mainKey.2) "walk"
        [.op .readLine 359 []] = walkKey := rfl
    simp only [entry,scope,elaborate,arguments,prim,direct,DeepHandlers.bind,key,
      HandlerComposition.lexical,Total] at all
    have bad := all (line d)
    simp only [walk sol walkReady d, pending_bind] at bad
    exact cutoff 248 419 d rfl (fun s => ⟨_,rfl⟩) bad

/-- The executable checker infers the relation without an annotation. -/
theorem inferred : (InputRank.complete solution []).isSome = true := by decide +kernel

/-- For each proposed depth, the host may return enough characters to
reach a cutoff at that depth. No finite approximation suffices. -/
theorem no_uniform_depth (d : Nat) :
    ¬Total (unfoldGroup solution.lexical d (solution.graph.startKey,[]) 0) := by
  have hit := solution.analysis.start
  rw [entry_id] at hit ⊢
  exact unbounded solution hit worker_ready d

theorem no_fixed_certificate (d : Nat) : ¬ Evidence solution.family [] d :=
  fun h => no_uniform_depth d (certified_guard_free solution.family [] d h).1.total

/-- Success with no possible finite certificate forces the checker to
select its well-founded strategy. -/
theorem select_adaptive {row} (f : HandlerExtension.Family row)
    (ok : (f.adaptive []).isSome) (unbounded : ∀ d, ¬ Evidence f [] d) :
    ∃ p, automatic f [] = some (.adaptive p) := by
  obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp ok
  refine ⟨p, ?_⟩
  unfold automatic
  split
  · rename_i d h
    exact False.elim (unbounded d (.inl h))
  · rw [hp]
    rfl

/-- One inferred program works for every host. Each individual run has
a finite source and target witness for the entire completed report. -/
def AllInputs {row} (f : HandlerExtension.Family row) : Prop :=
  ∃ strategy, automatic f [] = some strategy ∧
    ∀ {σ : Type} (host : IOEffects.Handler σ) (s : σ) (control : ContLinear.ControlObserver σ),
      let r := DeepHandlers.report host (DeepHandlers.execute 0 strategy.code) s control
      r.result ≠ none ∧ ∃ k,
        DeepHandlers.report host (f.source [] k) s control = r ∧
        DeepHandlers.report host (DeepHandlers.execute 0 (f.program [] k)) s control = r

theorem AllInputs.of_adaptive {row} {f : HandlerExtension.Family row}
    (h : ∃ p, automatic f [] = some (.adaptive p)) : AllInputs f := by
  obtain ⟨p, chosen⟩ := h
  refine ⟨_, chosen, ?_⟩
  intro σ host s control r
  obtain ⟨done, k, eq⟩ := (Strategy.adaptive (f := f) (args := []) p).finished host s control
  exact ⟨done, k, eq, by rw [f.correct]; exact eq⟩

theorem automatic_selects_adaptive :
    ∃ p, automatic solution.family [] = some (.adaptive p) :=
  select_adaptive _ inferred no_fixed_certificate

theorem for_every_input : AllInputs solution.family :=
  .of_adaptive automatic_selects_adaptive

#print axioms recovered
#print axioms no_uniform_depth
#print axioms automatic_selects_adaptive
#print axioms for_every_input

end Risp.HandlerGroup.InputExample
