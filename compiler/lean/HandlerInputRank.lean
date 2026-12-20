import HandlerTuple

/-!
Infer an ordered tuple of decreasing arguments per recursive component.
A call that decreases an earlier coordinate can reset every later one.
Each proposal is independently checked against the lexical definitions.
-/
namespace Risp.HandlerGroup.InputRank
open IOCompiler (Val)

structure Rank where
  level : String → Nat
  slots : String → List Nat
  phase : String → Nat
  arity : String → Nat

/-- Lifted closures receive their captures first. Align from the right
to project a slot through any saved prefix. -/
def Rank.pick (r : Rank) (name : String) (slot : Nat) (xs : List α) : Option α :=
  let pos := xs.length + slot
  if r.arity name ≤ pos then xs[pos - r.arity name]? else none

def width : Option Val → Nat
  | some (.str s) => s.length
  | some (.word n) => n.toNat
  | _ => 0

def measures (r : Rank) (i : Instance) (positions : List Nat) : List Nat :=
  positions.map (fun k => width (r.pick i.1.1 k i.2)) ++ [r.phase i.1.1]

def score (r : Rank) (i : Instance) : Nat × List Nat :=
  (r.level i.1.1, measures r i (r.slots i.1.1))

abbrev Earlier (r : Rank) (j i : Instance) : Prop :=
  Prod.Lex (· < ·) TupleLT (score r j) (score r i)

theorem wf (r : Rank) : WellFounded (Earlier r) :=
  InvImage.wf (score r) (Prod.lex Nat.lt_wfRel ⟨TupleLT,tuple_wf⟩).wf

inductive State where
  | off | tracked | positive (shorter : List Nat)
  deriving DecidableEq

def State.locals : State → List Nat
  | .positive shorter => shorter
  | _ => []

def State.nonempty : State → Bool
  | .positive _ => true
  | _ => false

/-- Retain independent guards and shorter local bindings for every
parameter. Handler clauses have their own unrelated local numbering. -/
def Mode := Nat → State
def Mode.off : Mode := fun _ => .off
def Mode.tracked : Mode := fun _ => .tracked

def guard (mode : Mode) (test : Fact) : Mode := fun k =>
  if mode k = .tracked ∧ (test = .empty k ∨ test = .zero k) then .positive [] else mode k

def shadow (i : Nat) (mode : Mode) (value : Fact) : Mode := fun k =>
  if k = i then .off else
    match mode k with
    | .positive xs =>
      let other := xs.filter (fun j => i != j)
      .positive (if value = .tail k ∨ value = .pred k then i :: other else other)
    | m => m

/-- Evidence for one pair of slots, shared by tuple and graph checks.
A true flag means strict descent, false means nonincrease. -/
def changeAt (r : Rank) (mode : Mode) (name : String) (xs : List Expr)
    (k j : Nat) : Option Bool :=
  match (r.pick name j xs).map fact with
  | some (.tail p) =>
    if mode k ≠ .off ∧ p = k then some (mode k).nonempty else none
  | some (.pred p) =>
    if (mode k).nonempty = true ∧ p = k then some true else none
  | some (.localArg p) =>
    if p ∈ (mode k).locals then some true
    else if mode k ≠ .off ∧ p = k then some false else none
  | _ => none

/-- No condition on the remaining arguments after a strict drop.
Weak comparisons defer the comparison to the next position.
The final tie is resolved by the phase when validating a rank. -/
def compareSlots (r : Rank) (mode : Mode) (name : String) (xs : List Expr)
    (tie : Bool) : List Nat → List Nat → Bool
  | [], [] => tie
  | k :: ks, j :: js =>
    match changeAt r mode name xs k j with
    | some true => true
    | some false => compareSlots r mode name xs tie ks js
    | none => false
  | _, _ => false

abbrev Rule := String → Mode → String → List Expr → Bool

def ordered (r : Rank) (owner : String) (mode : Mode) (name : String) (xs : List Expr)
    (tie : Bool) : Bool :=
  decide (r.level name < r.level owner) ||
    (decide (r.level name = r.level owner ∧ (r.slots owner).length = (r.slots name).length) &&
      compareSlots r mode name xs tie (r.slots owner) (r.slots name))

def edge (r : Rank) : Rule := fun owner mode name xs =>
  ordered r owner mode name xs (decide (r.phase name < r.phase owner))

/-- Traverse the same call sites when collecting graphs and checking
a proposed order. The checker replays the traversal independently. -/
structure Visit (α : Type) where
  skip : α
  both : α → α → α
  one : String → Mode → String → List Expr → α
  many : List String → (String → α) → α

mutual
  def scan (v : Visit α) (s : Flow) (owner : String) (c : Context) (mode : Mode) : Expr → α
    | .lit _ | .localVar _ | .fnVal .. | .lambda .. => v.skip
    | .op _ _ xs | .perform _ _ xs | .block xs => scanList v s owner c mode xs
    | .call name _ xs => v.both (scanList v s owner c mode xs) (v.one owner mode name xs)
    | .invoke _ target xs =>
      v.both (v.both (scan v s owner c mode target) (scanList v s owner c mode xs))
        (v.many (flow s c target).value (fun name => v.one owner mode name xs))
    | .branch test yes no =>
      v.both (v.both (scan v s owner c mode test) (scan v s owner c mode yes))
        (scan v s owner c (guard mode (fact test)) no)
    | .letIn i _ value rest =>
      v.both (scan v s owner c mode value)
        (scan v s owner (assign c i (flow s c value).value) (shadow i mode (fact value)) rest)
    | .handle body arms _ =>
      v.both (scan v s owner c mode body) (scanArms v s owner c arms)
  def scanList (v : Visit α) (s : Flow) (owner : String) (c : Context) (mode : Mode) :
      List Expr → α
    | [] => v.skip
    | x::xs => v.both (scan v s owner c mode x) (scanList v s owner c mode xs)
  def scanArms (v : Visit α) (s : Flow) (owner : String) (c : Context) : List Arm → α
    | [] => v.skip
    | .mk op site pre reply post caps saved :: more =>
      let env := armEnv s c op caps
      v.both (v.both (v.both (scanList v s owner env .off pre) (scan v s owner env .off reply))
        (scanList v s owner (afterEnv s env saved site) .off post)) (scanArms v s owner c more)
end

def verify (rule : Rule) : Visit Bool := ⟨true, (· && ·), rule, List.all⟩

abbrev check (rule : Rule) := scan (verify rule)
abbrev checkList (rule : Rule) := scanList (verify rule)
abbrev checkArms (rule : Rule) := scanArms (verify rule)

def checkAt (m : Module) (s : Flow) (r : Rank) (permit : Rule) (k : Key) : Bool :=
  match m.functions.find? (·.name == k.1) with
  | none => false
  | some d => decide (r.arity k.1 = d.params.length) && check permit s k.1 (context k.2) .tracked d.body

def valid (m : Module) (s : Flow) (r : Rank) := s.keys.all (checkAt m s r (edge r))

/-- The first coordinate counts reachable function names, including
the function itself. This places the caller above an entire recursive
component even when a read supplies arbitrarily large arguments. -/
private def graph (m : Module) (s : Flow) : List (String × String) :=
  (s.keys.flatMap fun k =>
    match m.functions.find? (·.name == k.1) with
    | none => []
    | some d => (flow s (context k.2) d.body).calls.map fun j => (k.1,j.1)).eraseDups

private def reach (edges : List (String × String)) (name : String) : List String :=
  (List.range edges.length).foldl (fun acc _ =>
    (acc ++ edges.filterMap (fun (x,y) => if x ∈ acc then some y else none)).eraseDups) [name]

private def table (t : List (String × Nat)) (n : String) : Nat := (t.lookup n).getD 0

/-- Only the arities matter for interpreting individual slots. -/
def layout (m : Module) : Rank :=
  let arities := m.functions.map fun d => (d.name,d.params.length)
  ⟨fun _ => 0, fun _ => [], fun _ => 0, table arities⟩

/-- Relax the phase inequalities for edges that forward the entire
tuple. An acyclic forwarding path visits each name at most once. -/
private def phases (m : Module) (s : Flow) (names : List String) (keys : List Key)
    (init : Rank) : Rank :=
  (List.range names.length).foldl (fun r _ =>
    let updated := names.map fun name =>
      let passed := keys.all fun k => k.1 != name || checkAt m s r (edge r) k
      (name, if passed then r.phase name else r.phase name + 1)
    {r with phase := fun n => (updated.lookup n).getD (init.phase n)}) init

/-- Skip the saved environment. Only explicit arguments are visible
at an indirect call site. Generic slots can forward either kind of value. -/
private def slots (m : Module) (s : Flow) (name : String) : List Nat :=
  match m.functions.find? (·.name == name) with
  | none => []
  | some d =>
    let operands := d.params.zipIdx.drop (s.saved name).length
    operands.filterMap fun
      | (.str, i) | (.word, i) | (.param .., i) => some i
      | _ => none

private abbrev Candidates := List (String × List Nat)

private def chooseColumn (finish : List (String × Nat) → Option Rank)
    (acc : List (String × Nat)) : Candidates → Option Rank
  | [] => finish acc
  | (x,positions) :: xs => positions.findSome? fun i => chooseColumn finish ((x,i)::acc) xs

/-- Extend a tuple only if every still-tied edge is nonincreasing
and some new edge becomes strict. Failed choices backtrack. Each
column consumes a distinct parameter from each member. -/
private def extend (m : Module) (s : Flow) (names : List String) (keys : List Key)
    (r : Rank) (choices : Candidates) : Nat → Option Rank
  | 0 => none
  | n+1 =>
    chooseColumn (fun column =>
      let assignments := names.map fun name => (name, r.slots name ++ [table column name])
      let next := {r with slots := fun name => (assignments.lookup name).getD (r.slots name)}
      let weak : Rule := fun f mode g xs => ordered next f mode g xs true
      let unchanged : Rule := fun f mode g xs =>
        ordered r f mode g xs false || !(ordered next f mode g xs false)
      if !keys.all (checkAt m s next weak) || keys.all (checkAt m s next unchanged) then none
      else
        let ranked := phases m s names keys next
        if keys.all (checkAt m s ranked (edge ranked)) then some ranked
        else
          let rest := choices.map fun (name,ps) => (name,ps.erase (table column name))
          extend m s names keys next rest n) [] choices

/-- Solve independent recursive components separately. The smallest
number of eligible parameters in the component bounds the tuple width.
There is no bound here on the number of calls or the length of a read. -/
private def search (m : Module) (s : Flow) : Option Rank := do
  let names := (s.keys.map Prod.fst).eraseDups
  let edges := graph m s
  let reachability := names.map fun name => (name,reach edges name)
  let reachable := fun name => (reachability.lookup name).getD []
  let heights := names.map fun n => (n, (reachable n).length)
  let level := table heights
  let cyclic := names.filter fun n => edges.any fun e => e.1 == n && level e.2 == level n
  let components := (cyclic.map fun n =>
    cyclic.filter fun k => level n == level k && (reachable n).contains k).eraseDups
  let mut r : Rank := {layout m with level}
  for group in components do
    let keys := s.keys.filter fun k => group.contains k.1
    let choices := group.map fun n => (n,slots m s n)
    let some count := (choices.map fun c => c.2.length).min? | none
    r ← extend m s group keys r choices count
  return r

/-- The search may use weak comparisons and partial assignments.
Only expose ranks rechecked with strict descent at every call site. -/
def propose (m : Module) (s : Flow) : Option Rank :=
  (search m s).filter (valid m s)

theorem propose_valid {m : Module} {s : Flow} {r : Rank}
    (found : propose m s = some r) : valid m s r = true := by
  unfold propose at found
  exact (Option.filter_eq_some_iff.mp found).2

#print axioms propose_valid
#print axioms wf
end Risp.HandlerGroup.InputRank
