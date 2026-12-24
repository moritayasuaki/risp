import HandlerInputEdges
import HandlerDynamic

/-!
The input-rank checker only assumes descent on edges that can actually
be taken. In particular the result of comparing a parameter with the
empty string constrains both the chosen arm and the recursive argument.
-/
namespace Risp.HandlerGroup.InputRank
open IOCompiler (Val)
open HandlerComposition (direct Term)
open HandlerWF (Follows Approaches)

variable {r : Rank} {i : Instance} {s : Flow} {c : Context} {ρ : Env}
  {l : Locals} {mode : Mode}

/-- Shared interface for lexicographic and size-change descent.
Each permitted call must relate the caller to the actual callee,
including its saved environment and evaluated operands. -/
structure Policy (r : Rank) where
  order : Instance → Instance → Prop
  permit : Rule
  sound : ∀ {i : Instance} {mode : Mode} {l : Locals} {xs : List Expr} {vs : List Val},
    Tracks r i mode l → ∀ (key : Key) (saved : List Val),
    permit i.1.1 mode key.1 xs = true → Values l xs vs → order (key,saved ++ vs) i

variable {p : Policy r}

private theorem known_bind (e : Expr) {k : Val → Body ρ row}
    (first : Follows p.order i (elaborate s c lexicalApply ρ l e))
    (next : ∀ v, Says l v (fact e) → Follows p.order i (k v)) :
    Follows p.order i (.letIn (elaborate s c lexicalApply ρ l e) k) := by
  by_cases h : fact e = .unknown
  · exact .letIn first (fun v => next v (by rw [h]; trivial))
  intro f g step n
  rcases known (s := s) (c := c) (ρ := ρ) (l := l) e h with ⟨msg,eq⟩ | ⟨v,hv,eq⟩
  · simp only [direct, eq, DeepHandlers.bind]
    exact .failed
  · simp only [direct, eq, DeepHandlers.bind]
    exact next v hv f g step n

private theorem abort_ok (msg : String) : Follows p.order i (abort (ρ := ρ) (r := row) msg) :=
  .widen .fail

private theorem prim_ok (site : Nat) (op : Op) (args : List Val) :
    Follows p.order i (prim ρ site op args) := by
  cases op, args using prim.fun_cases <;>
    simp only [prim] <;> first | exact .ret | exact .ask | exact .widen .fail

/-- Dispatch uses the concrete callback name. Each possible name must
have its own proof of descent for these operands. A closure contributes
a prefix of saved values before the evaluated operands. -/
theorem dispatch_ok {choices : Uses} {xs : List Expr} {args : List Val}
    (tr : Tracks r i mode l)
    (allowed : choices.value.all (fun name => p.permit i.1.1 mode name xs) = true)
    (operands : List Uses) (fn : Val) (related : Values l xs args) :
    Follows p.order i (dispatch s lexicalApply ρ choices operands fn args) := by
  cases closure : lexicalClosure fn with
  | none =>
    simp only [dispatch, lexicalApply, closure, Option.map_none]
    exact abort_ok _
  | some pair =>
    obtain ⟨name,saved⟩ := pair
    simp only [dispatch, lexicalApply, closure, Option.map_some]
    split
    · rename_i hit
      exact .widen (.call (p.sound tr (name, s.saved name ++ operands.map Uses.value)
        saved (List.all_eq_true.mp allowed name hit) related))
    · exact abort_ok _

private def ActionsOK (p : Policy r) (i : Instance) (a : Actions ρ rows) : Prop :=
  (∀ vs, Follows p.order i (a.start vs)) ∧
    ∀ env v, Follows p.order i (a.finish env v)

private theorem action_ok (site : Nat) (caps saved : List (Nat × IOFront.Ty))
    {before : Locals → Body ρ pre} {reply : Locals → Body ρ out}
    {after : Locals → Val → Body ρ post}
    (hb : ∀ locals, Follows p.order i (before locals))
    (hr : ∀ locals, Follows p.order i (reply locals))
    (ha : ∀ locals v, Follows p.order i (after locals v)) :
    ActionsOK p i (action lexicalApply l site caps saved before reply after) := by
  constructor
  · intro args
    simp only [action]
    split
    · exact abort_ok _
    · split
      · exact abort_ok _
      · exact .letIn (hb _) (fun _ => .widen (.letIn (hr _) (fun _ => .ret)))
  · intro env v
    simp only [action]
    split
    · split
      · exact abort_ok _
      · exact ha _ _
    · exact abort_ok _

private theorem choose_ok (b : Bool) {yes : Unit → Actions ρ x} {no : Unit → Actions ρ y}
    (hy : ActionsOK p i (yes ())) (hn : ActionsOK p i (no ())) :
    ActionsOK p i (chooseAction b yes no) := by
  cases b
  · exact hn
  · exact hy

mutual
  private theorem expression {c : Context} {l : Locals} {mode : Mode} (tr : Tracks r i mode l) (e : Expr)
      (ok : check p.permit s i.1.1 c mode e = true) :
      Follows p.order i (elaborate s c lexicalApply ρ l e) := by
    cases e with
    | lit | fnVal => exact .ret
    | localVar =>
      rw [elaborate]
      split
      · exact .ret
      · exact .fail
    | lambda =>
      rw [elaborate]
      split
      · exact .fail
      · exact .ret
    | op op site xs =>
      exact operands tr xs ok _ (fun vs _ => prim_ok site op vs)
    | perform site op xs =>
      exact operands tr xs ok _ (fun _ _ => .perform)
    | call name ty xs =>
      obtain ⟨args,smaller⟩ := Bool.and_eq_true_iff.mp ok
      rw [elaborate]
      exact operands tr xs args _ (fun vs h =>
        .call (p.sound tr (directKey s c name xs) [] smaller h))
    | invoke ty f xs =>
      simp only [check, scan, verify, Bool.and_eq_true] at ok
      rw [elaborate]
      refine .letIn (expression tr f ok.1.1) (fun fn => ?_)
      exact operands tr xs ok.1.2 _ (fun _ h => dispatch_ok tr ok.2 _ fn h)
    | branch test yes no =>
      simp only [check, scan, verify, Bool.and_eq_true] at ok
      rw [elaborate]
      refine known_bind test (expression tr test ok.1.1) ?_
      intro v hv
      cases v with
      | boolean b =>
        cases b
        · exact .widen (expression (tr.guard hv) no ok.2)
        · exact .widen (expression tr yes ok.1.2)
      | _ => exact .widen .fail
    | letIn j ty value rest =>
      simp only [check, scan, verify, Bool.and_eq_true] at ok
      rw [elaborate]
      exact known_bind value (expression tr value ok.1)
        (fun v ev => expression (tr.shadow j v ev) rest ok.2)
    | block xs => exact block tr .unit xs ok
    | handle body arms answer =>
      simp only [check, scan, verify, Bool.and_eq_true] at ok
      rw [elaborate, scope]
      exact .scope (.widen (expression tr body ok.1))
        (fun k => (clauses l answer arms ok.2 k).1)
        (fun k _ => (clauses l answer arms ok.2 k).2)

  private theorem clauses {c : Context} (outer : Locals) (answer : IOFront.Ty) (arms : List Arm)
      (ok : checkArms p.permit s i.1.1 c arms = true) (k : String) :
      ActionsOK p i (elaborateArms s c lexicalApply ρ outer answer arms k) := by
    cases arms with
    | nil => exact ⟨fun _ => .fail,fun _ _ => .fail⟩
    | cons arm more =>
      cases arm with
      | mk op site pre reply post caps saved =>
        simp only [checkArms, scanArms, verify, Bool.and_eq_true] at ok
        rw [elaborateArms]
        refine choose_ok _ ?_ (clauses outer answer more ok.2 k)
        refine action_ok site caps saved ?_ ?_ ?_
        · exact fun locals => block (.off _ _ locals) .unit pre ok.1.1.1
        · exact fun locals => expression (.off _ _ locals) reply ok.1.1.2
        · exact fun locals v => block (.off _ _ locals) v post ok.1.2

  private theorem block {c : Context} {l : Locals} {mode : Mode} (tr : Tracks r i mode l) (last : Val) (xs : List Expr)
      (ok : checkList p.permit s i.1.1 c mode xs = true) :
      Follows p.order i (sequence s c lexicalApply ρ l last xs) := by
    cases xs with
    | nil => exact .ret
    | cons x xs =>
      simp only [checkList, scanList, verify, Bool.and_eq_true] at ok
      rw [sequence]
      exact .letIn (expression tr x ok.1) (fun v => block tr v xs ok.2)

  private theorem operands {c : Context} {l : Locals} {mode : Mode} (tr : Tracks r i mode l) (xs : List Expr)
      (ok : checkList p.permit s i.1.1 c mode xs = true) {row} (next : List Val → Body ρ row)
      (step : ∀ vs, Values l xs vs → Follows p.order i (next vs)) :
      Follows p.order i (arguments s c lexicalApply ρ l xs next) := by
    cases xs with
    | nil => exact step [] .nil
    | cons x xs =>
      simp only [checkList, scanList, verify, Bool.and_eq_true] at ok
      rw [arguments]
      refine .widen (known_bind x (expression tr x ok.1) ?_)
      intro v hv
      exact operands tr xs ok.2 _ (fun vs h => step _ (.cons hv h))
end

private theorem accepts_length {ts : List IOFront.Ty} {vs : List Val}
    (ok : accepts ts vs = true) : ts.length = vs.length := by
  induction ts, vs using accepts.induct <;> simp_all [accepts]

/-- Derivation is checked against the actual lexical body at each
reachable call context, not against a separately supplied call graph. -/
theorem Policy.follows {m : Module} (p : Policy r) (sol : Solution m)
    (ok : sol.analysis.data.keys.all (checkAt m sol.analysis.data r p.permit) = true) (i : Instance) :
    Follows p.order i (sol.lexical i) := by
  obtain ⟨key,vs⟩ := i
  unfold Solution.lexical Solution.withResolver
  dsimp only
  split
  · exact abort_ok _
  · rename_i d found
    split
    · rename_i ready
      split
      · rename_i typed
        have pass := List.all_eq_true.mp ok key ready
        simp only [checkAt, found, Bool.and_eq_true, decide_eq_true_eq] at pass
        have arity := pass.1.trans (accepts_length typed)
        exact .widen (expression (.start r (key,vs) arity) d.body pass.2)
      · exact abort_ok _
    · exact abort_ok _

theorem follows {m : Module} (sol : Solution m) (r : Rank)
    (ok : valid m sol.analysis.data r = true) (i : Instance) :
    Follows (Earlier r) i (sol.lexical i) :=
  Policy.follows (r := r) ⟨Earlier r, edge r, edge_sound⟩ sol ok i

/-- Every inferred order is well founded and covers all concrete
direct and indirect calls in the lexical program. -/
theorem propose_sound {m : Module} (sol : Solution m)
    (found : propose m sol.analysis.data = some r) :
    WellFounded (Earlier r) ∧ ∀ i, Follows (Earlier r) i (sol.lexical i) :=
  ⟨wf r, follows sol r (propose_valid found)⟩

/-- Both inference strategies use the same linked compiler and the
same convergence proof for every host and observer. -/
def compileOrder {m : Module} (sol : Solution m) (args : List Val)
    (order : Instance → Instance → Prop) [DecidableRel order]
    (sound : WellFounded order ∧ ∀ i, Follows order i (sol.lexical i)) :
    HandlerExtension.Completion (fun d =>
      HandlerComposition.unfoldGroup sol.lexical d (sol.graph.startKey,args) 0) :=
  ⟨HandlerWF.dynamicCompile order sound.1 sol.linked (sol.graph.startKey,args), by
    rw [sol.linked_eq]
    exact HandlerWF.dynamic_total order sound.1 sol.lexical sound.2 _ _⟩

#print axioms propose_sound
#print axioms dispatch_ok
#print axioms compileOrder
#print axioms Policy.follows
end Risp.HandlerGroup.InputRank
