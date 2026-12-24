import HandlerInputSound
import HandlerSCTExact

/-!
Size-change termination for lexical handler groups. No parameter
order is chosen. The analysis follows changes between any explicit
argument positions and stores composed paths in dynamically reordered ROBDDs.
-/
namespace Risp.HandlerGroup
namespace SizeChange
open InputRank
open IOCompiler (Val)

def graph (r : Rank) (owner : String) (mode : Mode) (name : String) (xs : List Expr) : Graph :=
  ⟨owner, name, (List.range (r.arity name)).map fun j =>
    (List.range (r.arity owner)).findSome? fun k =>
      (changeAt r mode name xs k j).map (fun b => (k,b))⟩

private def size (r : Rank) (i : Instance) (k : Nat) : Nat :=
  width (r.pick i.1.1 k i.2)

private def collect (r : Rank) : Visit (List Graph) :=
  ⟨[], List.append, fun f mode g xs => [graph r f mode g xs], fun ns k => ns.flatMap k⟩

/-- Keep alternatives separate, even at the same site. Forgetting
which alternative was taken could invent a thread of descent. -/
def graphs (m : Module) (s : Flow) : List Graph :=
  (s.keys.flatMap fun k =>
    match m.functions.find? (·.name == k.1) with
    | none => []
    | some d => scan (collect (layout m)) s k.1 (context k.2) .tracked d.body).eraseDups

theorem graph_fits {r : Rank} {i : Instance} {mode : Mode} {l : Locals}
    {xs : List Expr} {vs : List Val} (h : Tracks r i mode l) (key : Key)
    (saved : List Val) (related : Values l xs vs) :
    Fits (fun z : Instance => z.1.1) (size r) (graph r i.1.1 mode key.1 xs)
      i (key,saved ++ vs) := by
  refine ⟨rfl,rfl,?_⟩
  intro j k b hit
  obtain ⟨within,arc⟩ := List.getElem?_eq_some_iff.mp hit
  simp only [graph,List.getElem_map,List.getElem_range] at arc
  obtain ⟨p,_,found⟩ := List.exists_of_findSome?_eq_some arc
  obtain ⟨v,change,eq⟩ := Option.map_eq_some_iff.mp found
  cases eq
  have result := changeAt_sound h key saved related change
  exact result

private def policy (r : Rank) (gs : List Graph) : Policy r where
  order := Step (fun i => i.1.1) (size r) gs
  permit f mode g xs := decide (graph r f mode g xs ∈ gs)
  sound tr key saved ok related :=
    ⟨_,of_decide_eq_true ok, graph_fits tr key saved related⟩

/-- Check each direct and possible indirect call against the original
bodies. Only the finite closure test uses composed edges. -/
def checksEdges (m : Module) (s : Flow) (gs : List Graph) : Bool :=
  s.keys.all (checkAt m s (layout m) (policy (layout m) gs).permit)

/-- Specification retained for proofs and regression tests. -/
def referencePropose (m : Module) (s : Flow) : Option (List Graph) :=
  let base := graphs m s
  let closure := saturate base
  if checksEdges m s base && closure.all passes then some closure else none

/-- Validate all original edges, even those eliminated before path
composition. This ensures that calls between components are covered. -/
def proposeWith (m : Module) (s : Flow) (limit : Option Nat) : Option ROBDD.Exact.Certificate :=
  let base := graphs m s
  if checksEdges m s base then ROBDD.Exact.optimize base limit else none

def propose (m : Module) (s : Flow) := proposeWith m s ROBDD.Exact.automaticLimit

theorem proposeWith_eq_reference (m : Module) (s : Flow) (limit : Option Nat) :
    (proposeWith m s limit).isSome = (referencePropose m s).isSome := by
  unfold proposeWith referencePropose
  dsimp only
  split
  · rename_i ok
    rw [ROBDD.Exact.optimize_eq, ok, Bool.true_and]
    split <;> simp_all
  · simp_all

theorem propose_eq_reference (m : Module) (s : Flow) :
    (propose m s).isSome = (referencePropose m s).isSome :=
  proposeWith_eq_reference m s _

/-- The compiler only needs to test original edges, even if their
composition closure is large. -/
abbrev Descent (m : Module) (s : Flow) :=
  Step (fun i : Instance => i.1.1) (size (layout m)) (graphs m s)

theorem reference_sound {m : Module} (sol : Solution m) {gs : List Graph}
    (found : referencePropose m sol.analysis.data = some gs) :
    WellFounded (Descent m sol.analysis.data) ∧
      ∀ i, HandlerWF.Follows (Descent m sol.analysis.data) i (sol.lexical i) := by
  simp only [referencePropose, Option.ite_none_right_eq_some, Bool.and_eq_true] at found
  obtain ⟨⟨ok,test⟩,_⟩ := found
  let base := graphs m sol.analysis.data
  have closed : Closed (saturate base) := fun ha hb same => saturate_closed base ha hb same
  constructor
  · refine Subrelation.wf ?_ (step_wf (name := fun i : Instance => i.1.1)
      (size := size (layout m)) closed test)
    rintro x y ⟨g,hg,fit⟩
    exact ⟨g,mem_saturate hg,fit⟩
  · exact (policy (layout m) base).follows sol ok

theorem propose_sound {m : Module} (sol : Solution m) {gs : ROBDD.Exact.Certificate}
    (found : propose m sol.analysis.data = some gs) :
    WellFounded (Descent m sol.analysis.data) ∧
      ∀ i, HandlerWF.Follows (Descent m sol.analysis.data) i (sol.lexical i) := by
  have same := propose_eq_reference m sol.analysis.data
  rw [found] at same
  obtain ⟨_,hit⟩ := Option.isSome_iff_exists.mp same.symm
  exact reference_sound sol hit

#print axioms proposeWith_eq_reference
#print axioms propose_eq_reference
#print axioms graph_fits
#print axioms propose_sound
end SizeChange

/-- Try tuple descent first. If no order works, follow argument
threads through every possible sequence of calls. -/
def InputRank.complete {m : Module} (sol : Solution m) (args : List IOCompiler.Val) :
    Option (HandlerExtension.Completion (fun d =>
      HandlerComposition.unfoldGroup sol.lexical d (sol.graph.startKey,args) 0)) :=
  match found : InputRank.propose m sol.analysis.data with
  | some r => some (InputRank.compileOrder sol args (InputRank.Earlier r) (InputRank.propose_sound sol found))
  | none =>
    match checked : SizeChange.propose m sol.analysis.data with
    | none => none
    | some _ => some (InputRank.compileOrder sol args _ (SizeChange.propose_sound sol checked))

/-- The previous algorithm, with the same tuple check and compiler. -/
def InputRank.referenceComplete {m : Module} (sol : Solution m) (args : List IOCompiler.Val) :
    Option (HandlerExtension.Completion (fun d =>
      HandlerComposition.unfoldGroup sol.lexical d (sol.graph.startKey,args) 0)) :=
  match found : InputRank.propose m sol.analysis.data with
  | some r => some (InputRank.compileOrder sol args (InputRank.Earlier r) (InputRank.propose_sound sol found))
  | none =>
    match checked : SizeChange.referencePropose m sol.analysis.data with
    | none => none
    | some _ => some (InputRank.compileOrder sol args _ (SizeChange.reference_sound sol checked))

/-- The closure is proof evidence only. Both procedures produce
identical executable code on success and reject the same inputs. -/
theorem InputRank.complete_eq_reference {m : Module} (sol : Solution m)
    (args : List IOCompiler.Val) :
    InputRank.complete sol args = InputRank.referenceComplete sol args := by
  have eq := SizeChange.propose_eq_reference m sol.analysis.data
  unfold InputRank.complete InputRank.referenceComplete
  split
  · rfl
  · split <;> split <;> first | rfl | simp_all

/-- A successful certificate, at any choice of ordering policy, makes
the production strategy available independently of all arguments. -/
theorem SizeChange.complete_of {m : Module} (sol : Solution m) {limit c}
    (found : SizeChange.proposeWith m sol.analysis.data limit = some c)
    (args : List IOCompiler.Val) : (InputRank.complete sol args).isSome = true := by
  have ok := (SizeChange.propose_eq_reference m sol.analysis.data).trans
    (SizeChange.proposeWith_eq_reference m sol.analysis.data limit).symm
  rw [found] at ok
  unfold InputRank.complete
  split
  · rfl
  · split
    · simp_all
    · rfl

def SizeChange.ordering {m : Module} (sol : Solution m) :
    Option { _report : HandlerExtension.OrderReport //
      ∀ args, (InputRank.complete sol args).isSome = true } :=
  match found : SizeChange.proposeWith m sol.analysis.data none with
  | some (.exact p before rootCount work peak largest stats) =>
    let order := p.order.map fun x => (p.layout.decode x.1,x.2)
    some ⟨⟨order,before,p.table.nodeCount,rootCount,work,peak,largest,
      stats.subsets,stats.repairs,stats.complete,stats.recovered,stats.cutVisits,
      stats.coverVisits,stats.projectWork,stats.projectPeak,stats.expanded,stats.replay,stats.assignments,stats.extras,
      stats.rolling,stats.layerPeak⟩,
      SizeChange.complete_of sol found⟩
  | _ => none

/-- Interpret the user-visible order using logical argument numbers.
Both sizes refer to the actual shared tables of the checked closure. -/
theorem SizeChange.ordering_optimal {m : Module} (sol : Solution m) {r}
    (found : SizeChange.ordering sol = some r) :
    ∃ p : SizeChange.ROBDD.Exact.Packed,
      SizeChange.ROBDD.Exact.Minimum (SizeChange.graphs m sol.analysis.data)
        (.exact p r.val.before r.val.rootCount r.val.work r.val.peak r.val.largest
          ⟨r.val.subsets,r.val.repairs,r.val.sparse,r.val.recovered,r.val.cutVisits,
            r.val.coverVisits,r.val.projectWork,r.val.projectPeak,r.val.expanded,r.val.replay,r.val.assignments,r.val.extras,
            r.val.rolling,r.val.layerPeak⟩) ∧
      r.val.order = p.order.map (fun x => (p.layout.decode x.1,x.2)) ∧
      r.val.after = p.table.nodeCount := by
  unfold SizeChange.ordering at found
  split at found
  · rename_i p before rootCount work peak largest stats accepted
    cases found
    simp only [SizeChange.proposeWith,Option.ite_none_right_eq_some] at accepted
    exact ⟨p,SizeChange.ROBDD.Exact.minimum accepted.2,rfl,rfl⟩
  · contradiction

/-- Bound the displayed search counters using the displayed support
length. The public order uses logical slots, which preserves length. -/
theorem SizeChange.ordering_bound {m : Module} (sol : Solution m) {r}
    (found : SizeChange.ordering sol = some r) :
    let n := r.val.order.length
    r.val.work ≤ 4^n ∧
      r.val.peak ≤ (n+2) * (3 * (r.val.rootCount + r.val.before)) ∧
      r.val.largest ≤ n ∧
      (r.val.largest ≤ n/2 → r.val.work ≤ 2^n) ∧
      (∀ d, r.val.largest ≤ n/2 + d → r.val.work ≤ 4^d * 2^n) ∧
      r.val.subsets ≤ 2^n ∧ r.val.repairs ≤ n * (r.val.before + 1) ∧
      r.val.cutVisits ≤ 2^n ∧
      r.val.extras ≤ 2^n ∧
      r.val.rolling ≤ 2^n ∧ r.val.layerPeak ≤ n * (n * (r.val.before + 1)) ∧
      r.val.attemptSteps ≤ 10 * 2^n ∧
      r.val.attemptSteps + r.val.assignmentBudget ≤ (10+n*(n-1)) * 2^n ∧
      r.val.projectPeak ≤ (n+2) * (3 * (r.val.rootCount + r.val.rootCount * r.val.before)) ∧
      ((r.val.sparse || r.val.recovered) = true → r.val.work = 0) := by
  obtain ⟨p,minimum,order,_⟩ := SizeChange.ordering_optimal sol found
  obtain ⟨_,_,_,_,_,_,_,_,same,search,bounds,_⟩ := minimum
  obtain ⟨rfl,cost,width,rfl,rfl,rfl,rfl⟩ := SizeChange.ROBDD.Exact.Certificate.exact.inj same
  rw [search] at bounds
  simp only [HandlerExtension.OrderReport.assignmentBudget,order,List.length_map,cost,width]
  have b := bounds.balanced
  exact ⟨b.four,b.peak,b.largest,b.two,fun _ => b.slack,bounds.subsets,bounds.repairs,
    bounds.cut,bounds.extras,bounds.rolling,bounds.layerPeak,bounds.total,bounds.combined,bounds.projectionPeak,bounds.fast⟩

#print axioms SizeChange.ordering_bound
#print axioms SizeChange.ordering_optimal
#print axioms SizeChange.complete_of
#print axioms SizeChange.ordering
#print axioms InputRank.complete_eq_reference
#print axioms InputRank.complete
end Risp.HandlerGroup
