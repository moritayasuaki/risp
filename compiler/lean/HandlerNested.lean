import HandlerRanking
import HandlerNestedSyntax

/-! The same expression tree determines both the independent Rust rendering
and an indexed lexical program. Each subtree computes an escaping row and
a call bound. No handler depth or countdown value is fixed by the proof. -/
namespace Risp.HandlerNested

open HandlerNestedSyntax (Kind Action Clause Expr Producer)
open HandlerComposition (Term Smaller Group Ranked lowerGroup unfoldGroup)
open IOCompiler (Val)
open EffectHandlers (Label Row Closed residual)
open HandlerExtension (CheckedModule Entry)

private def label : Kind → Label
  | .print => .host .print
  | .eprint => .host .eprint
  | .perform key => .operation key

inductive Call where
  | main
  | loop (p : Producer) (n : UInt32)

def rows (root : Row) : Call → Row
  | .main => root
  | .loop p _ => [.operation p.key, label p.base.kind]

def rank (total : Nat) : Call → Nat
  | .main => total + 2
  | .loop _ n => n.toNat + 1

private def action (site : Nat) (text : String) : (kind : Kind) → Term (rows root) [label kind]
  | .print => .ask (.print text) (fun _ => .unit) site
  | .eprint => .ask (.eprint text) (fun _ => .unit) site
  | .perform key => .perform site key [.str text]

private theorem action_small (site text kind) :
    Smaller (rank total) bound (action (root := root) site text kind) := by
  cases kind <;> trivial

private def text : Val → String
  | .str s => s
  | _ => ""

private def effects (xs : List Action) := xs.map fun a => label a.kind

private def actions (arg result : Val) : (xs : List Action) → Term (rows root) (effects xs)
  | [] => .ret result
  | a :: xs =>
    .letIn (action a.site (a.value.getD (text arg)) a.kind)
      (fun _ => actions arg result xs)

private theorem actions_small (arg result xs) :
    Smaller (rank total) bound (actions (root := root) arg result xs) := by
  induction xs with
  | nil => trivial
  | cons a xs ih => exact ⟨action_small .., fun _ => ih⟩

/-- The independent summaries of sibling expressions add their costs.
This yields a conservative rank for main and a separate trace preview cost. -/
structure Plan where
  row : Row
  iterations : Nat
  term : (root : Row) → Term (rows root) row
  smaller : ∀ root total, iterations ≤ total →
    Smaller (rank total) (total+2) (term root)

private def sequenceOf (a b : Plan) : Plan where
  row := a.row ++ b.row
  iterations := a.iterations + b.iterations
  term root := .letIn (a.term root) (fun _ => b.term root)
  smaller root total h :=
    ⟨a.smaller root total (by omega), fun _ => b.smaller root total (by omega)⟩

/-- Pass the payload across the transfer only if the suffix needs it. -/
private def install (cl : Clause) (body : Plan) : Plan where
  row := (residual (· == cl.key) body.row (fun _ => effects cl.before ++ effects cl.after)).eraseDups
  iterations := body.iterations
  term root := .scope (· == cl.key) (body.term root)
    (pre := fun _ => effects cl.before) (post := fun _ => effects cl.after)
    (fun _ args =>
      let arg := args.headD .unit
      let saved := if cl.after.any (·.value.isNone) then arg else .unit
      actions arg saved cl.before)
    (fun _ _ _ => (cl.site,.unit))
    (fun _ _ saved _ => actions saved .unit cl.after)
  smaller root total h :=
    ⟨body.smaller root total h, fun _ _ => actions_small .., fun _ _ _ _ => actions_small ..⟩

mutual
  def elaborate : Expr → Plan
    | .action a => ⟨[label a.kind], 0, fun _ => action a.site (a.value.getD "") a.kind,
        fun _ _ _ => action_small ..⟩
    | .countdown p n => ⟨[.operation p.key, label p.base.kind], n.toNat,
        fun _ => .call (Call.loop p n), fun _ _ h => by simp only [Smaller, rank]; omega⟩
    | .block xs => sequence xs
    | .handle body cl => install cl (elaborate body)

  def sequence : List Expr → Plan
    | [] => ⟨[], 0, fun _ => .ret .unit, fun _ _ _ => trivial⟩
    | x :: xs => sequenceOf (elaborate x) (sequence xs)
end

/-- Wrapping addition in the emitted tail loop decreases the mathematical
rank exactly once on the nonzero branch, including at UInt32.max. -/
theorem decrease (n : UInt32) (nz : n ≠ 0) : (n + 4294967295).toNat + 1 = n.toNat := by
  have h := n.toNat_lt
  have hn : n.toNat ≠ 0 := fun h => nz (UInt32.toNat_inj.mp h)
  rw [UInt32.toNat_add]
  change (n.toNat + 4294967295) % 4294967296 + 1 = n.toNat
  omega

def Plan.group (plan : Plan) : Group (rows plan.row)
  | .main => plan.term plan.row
  | .loop p n =>
    if n = 0 then
      .widen (action p.base.site (p.base.value.getD "") p.base.kind) (by simp [rows])
    else
      .widen (.letIn (.perform p.site p.key [.str (toString n)])
        (fun _ => .call (Call.loop p (n + 4294967295)))) (by simp [rows])

theorem Plan.ranked (plan : Plan) : Ranked plan.group (rank plan.iterations) := by
  intro i
  cases i with
  | main => exact ⟨by simp [rank], plan.smaller _ _ (Nat.le_refl _)⟩
  | loop p n =>
    refine ⟨by simp [rank], ?_⟩
    rw [group]
    split
    · exact action_small ..
    · rename_i nz
      exact ⟨True.intro, fun _ => by simp only [Smaller,rank,decrease n nz]; omega⟩

/-- A loop invariant independent of recursive call unfolding. The natural
counter in this specification cannot wrap or skip zero. The body sends
each positive decimal once, then executes the base action exactly once.
Requests are still open, so any surrounding handlers can consume them. -/
def countdown {d : Nat} (p : Producer) : Nat → DeepHandlers.Flow d d
  | 0 =>
    let text := p.base.value.getD ""
    match p.base.kind with
    | .print => .ask (.print text) (fun _ => .done ⟨.unit,.unit⟩) (some p.base.site)
    | .eprint => .ask (.eprint text) (fun _ => .done ⟨.unit,.unit⟩) (some p.base.site)
    | .perform key => .request p.base.site key [.str text] (fun v => .done ⟨v,.unit⟩)
  | n+1 => .request p.site p.key [.str (toString (n+1))] (fun _ => countdown p n)

private theorem countdown_returns (p : Producer) (n d : Nat) :
    DeepHandlers.bind (countdown (d := d) p n)
      (fun x => .done ⟨x.value,.unit⟩) = countdown (d := d) p n := by
  induction n with
  | zero => cases h : p.base.kind <;> simp only [countdown, h,
      DeepHandlers.bind]
  | succ n ih => simp only [countdown, DeepHandlers.bind, ih]

private theorem Plan.loop_zero (plan : Plan) (p : Producer) (depth d : Nat) :
    unfoldGroup plan.group (depth+1) (.loop p 0) d =
      countdown (d := d) p 0 := by
  simp only [unfoldGroup.eq_2, group.eq_2, ↓reduceIte, HandlerComposition.direct, countdown]
  cases h : p.base.kind <;> simp only [action, HandlerComposition.direct]

private theorem Plan.loop_step (plan : Plan) (p : Producer) (n : UInt32) (depth d : Nat)
    (nz : n ≠ 0) :
    unfoldGroup plan.group (depth+1) (.loop p n) d =
      DeepHandlers.Flow.request p.site p.key [.str (toString n.toNat)] (fun _ =>
        DeepHandlers.bind (unfoldGroup plan.group depth (.loop p (n + 4294967295)) d)
          (fun x => .done ⟨x.value,.unit⟩)) := by
  have digits : toString n = toString n.toNat := rfl
  simp only [unfoldGroup.eq_2, group.eq_2, nz, ↓reduceIte, HandlerComposition.direct,
    DeepHandlers.bind, digits]

theorem Plan.loop_exact (plan : Plan) (p : Producer) (n : UInt32) (d : Nat)
    {depth : Nat} (bound : n.toNat < depth) :
    unfoldGroup plan.group depth (.loop p n) d =
      countdown (d := d) p n.toNat := by
  induction depth generalizing n with
  | zero => omega
  | succ depth ih =>
    by_cases nz : n = 0
    · subst n
      exact plan.loop_zero p depth d
    · have dec := decrease n nz
      have step := ih (n + 4294967295) (Nat.le_trans (Nat.le_of_eq dec) (Nat.le_of_lt_succ bound))
      rw [loop_step plan p n depth d nz]
      simp only [step, ← dec, countdown, countdown_returns]

/-- Calling the compiled producer in any handler context gives the same
flow as the mathematical countdown, even with pending outer actions. -/
theorem Plan.loop_in_context (plan : Plan) (p : Producer) (n : UInt32)
    (stack : DeepHandlers.Stack out d) {depth : Nat} (bound : n.toNat < depth) :
    DeepHandlers.run stack (DeepHandlers.execute d (HandlerRecursion.compile
      (lowerGroup plan.group) depth (.loop p n))) =
      DeepHandlers.run stack (countdown (d := d) p n.toNat) := by
  exact (HandlerComposition.in_context plan.group depth (.loop p n) stack).trans
    (congrArg (fun t : DeepHandlers.Flow d d => DeepHandlers.run stack t)
      (plan.loop_exact p n d bound))

def Plan.source (p : Plan) := unfoldGroup p.group (p.iterations+2) .main 0
def Plan.program (p : Plan) :=
  HandlerRecursion.compile (lowerGroup p.group) (p.iterations+2) .main

theorem Plan.correct (p : Plan) : DeepHandlers.execute 0 p.program = p.source := by
  unfold program source
  rw [HandlerRecursion.recursive_lowering, HandlerComposition.lexical_unfolding]

theorem Plan.complete (p : Plan) (host : IOEffects.Handler σ) (s : σ)
    (control : ContLinear.ControlObserver σ) :
    let src := DeepHandlers.report host p.source s control
    src.result ≠ none ∧ DeepHandlers.report host (DeepHandlers.execute 0 p.program) s control = src :=
  HandlerComposition.termination p.ranked (i := .main) (Nat.le_refl _) host s control

private def hostOnly : Label → Bool
  | .host _ => true
  | .operation _ => false

private theorem closed {r : Row} (ok : r.all hostOnly = true) : Closed r := by
  intro key mem
  exact Bool.false_ne_true (List.all_eq_true.mp ok _ mem)

def Plan.entry (p : Plan) (h : Closed p.row) : Entry where
  name := "main"
  source := fun _ _ => p.source
  program := fun _ _ => p.program
  correspondence := fun _ _ => p.correct
  row := p.row
  admits := fun _ _ => HandlerRecursion.admits (group := lowerGroup p.group)
    (rows := rows p.row) (fun i => HandlerComposition.lower_admits (p.group i)) _ .main
  closed := h

def prepare (forms : List IOReader.Tree) : Except String CheckedModule := do
  let m ← HandlerNestedSyntax.read forms
  let plan := elaborate m.body
  if h : plan.row.all hostOnly = true then
    return ⟨[plan.entry (closed h)], fun kind => HandlerNestedSyntax.render kind m⟩
  else throw "unhandled operation in nested entry"

/-- The nested reader never assigns a cutoff to an accepted entry, even
if the countdown is too large to preview in the CLI. -/
theorem prepared_complete {forms m e}
    (ok : prepare forms = .ok m) (member : e ∈ m.entries)
    (a b : String) (host : IOEffects.Handler σ) (s : σ) (control : ContLinear.ControlObserver σ) :
    let src := DeepHandlers.report host (e.source a b) s control
    src.result ≠ none ∧
      DeepHandlers.report host (DeepHandlers.execute 0 (e.program a b)) s control = src := by
  cases parsed : HandlerNestedSyntax.read forms with
  | error err => simp [prepare, parsed, bind, Except.bind] at ok
  | ok mod =>
    by_cases h : (elaborate mod.body).row.all hostOnly = true
    · simp [prepare, parsed, h, bind, Except.bind, pure, Except.pure] at ok
      subst m
      simp only [List.mem_singleton] at member
      subst e
      exact (elaborate mod.body).complete host s control
    · simp [prepare, parsed, h, bind, Except.bind, throw] at ok

#print axioms prepared_complete
#print axioms decrease
#print axioms Plan.ranked
#print axioms Plan.loop_in_context
#print axioms Plan.complete
end Risp.HandlerNested
