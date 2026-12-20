import HandlerGroupCalls

/-! Value flow for recursive callbacks. A context distinguishes the function
values supplied at each argument position. Scalar values are erased so a
countdown or an input-driven loop does not generate new contexts. Captures
at repeated visits to the same lambda are joined position by position. -/
namespace Risp.HandlerGroup
open IOFront (Ty)

abbrev Names := List String
abbrev Facts := List Names
abbrev Key := String × Facts
abbrev Context := Nat → Names

def context (xs : Facts) : Context := fun i => xs[i]?.getD []
def assign (c : Context) (i : Nat) (x : Names) : Context :=
  fun j => if i == j then x else c j
def pick (c : Context) (caps : List (Nat × Ty)) := caps.map (fun (i,_) => c i)

private def union (a b : Names) := (a ++ b).eraseDups.mergeSort (· ≤ ·)

private def combine : Facts → Facts → Facts
  | [], ys => ys
  | xs, [] => xs
  | x::xs, y::ys => union x y :: combine xs ys

/-- These positions can carry callbacks across a control boundary.
Repeated visits to the same position join their possible values, without
mixing different operations that happen to have the same signature. -/
inductive Port where
  | capture (name : String)
  | payload (key : String)
  | reply (key : String)
  | answer (resumeSite : Nat)
  deriving DecidableEq

def Plan.startKey {m} (p : Plan m) : Key :=
  (p.root.name, p.root.params.map fun t =>
    (inputs m p.root).filterMap fun (name,sig) => if t == sig then some name else none)

structure Flow where
  keys : List Key := []
  results : List (Key × Names) := []
  ports : List (Port × Facts) := []

def Flow.returned (s : Flow) (k : Key) := (s.results.lookup k).getD []
def Flow.atPort (s : Flow) (p : Port) := (s.ports.lookup p).getD []
def Flow.saved (s : Flow) (name : String) := s.atPort (.capture name)

def armEnv (s : Flow) (c : Context) (op : Operation) (caps : List (Nat × Ty)) : Context :=
  context (pick c caps ++ s.atPort (.payload op.key))

def afterEnv (s : Flow) (pre : Context) (saved : List (Nat × Ty)) (site : Nat) : Context :=
  let xs := (s.atPort (.answer site)).headD []
  context (pick pre saved ++ [xs,xs])

/-- The abstract value plus all calls and transfers needed
to justify it. Reading a closure does not enter its body. -/
structure Uses where
  value : Names := []
  calls : List Key := []
  transfers : List (Port × Facts) := []

private def merge (a b : Uses) (out : Names) : Uses :=
  ⟨out,a.calls ++ b.calls,a.transfers ++ b.transfers⟩

private def together (xs : List Uses) (out : Names) : Uses :=
  ⟨out,xs.flatMap Uses.calls,xs.flatMap Uses.transfers⟩

def Flow.indirect (s : Flow) (f : Uses) (args : List Uses) : List Key :=
  f.value.map fun n => (n,s.saved n ++ args.map Uses.value)

private def entered (s : Flow) (keys : List Key) (operands : List Uses) : Uses :=
  let out := together operands ((keys.flatMap s.returned).eraseDups)
  {out with calls := keys ++ out.calls}

mutual
  def flow (s : Flow) (c : Context) : Expr → Uses
    | .lit _ => {}
    | .localVar i => {value := c i}
    | .fnVal n .. => {value := [n]}
    | .lambda site caps .. =>
      {value := [lambdaName site], transfers := [(.capture (lambdaName site),pick c caps)]}
    | .op _ _ xs => together (flowList s c xs) []
    | .call n _ xs =>
      let args := flowList s c xs
      entered s [(n,args.map Uses.value)] args
    | .invoke _ target xs =>
      let f := flow s c target
      let args := flowList s c xs
      entered s (s.indirect f args) (f::args)
    | .branch test yes no =>
      let y := flow s c yes
      let n := flow s c no
      together [flow s c test,y,n] (union y.value n.value)
    | .letIn i _ value rest =>
      let v := flow s c value
      let r := flow s (assign c i v.value) rest
      merge v r r.value
    | .block xs =>
      let vs := flowList s c xs
      together vs (vs.getLast?.getD {}).value
    | .perform _ op xs =>
      let args := flowList s c xs
      let result := together args ((s.atPort (.reply op.key)).headD [])
      {result with transfers := (.payload op.key,args.map Uses.value) :: result.transfers}
    | .handle body arms _ =>
      let b := flow s c body
      let a := flowArms s c arms
      let result := merge b a (union b.value a.value)
      -- A resumption sees the delimited body's answer, possibly transformed
      -- by any inner resumption in the same handler.
      let answers := arms.map fun (.mk _ site ..) => (Port.answer site, [result.value])
      {result with transfers := answers ++ result.transfers}
  def flowList (s : Flow) (c : Context) : List Expr → List Uses
    | [] => []
    | x::xs => flow s c x :: flowList s c xs
  def flowArms (s : Flow) (c : Context) : List Arm → Uses
    | [] => {}
    | .mk op site pre reply post caps saved :: more =>
      let env := armEnv s c op caps
      let next := afterEnv s env saved site
      let tail := flowList s next post
      let rest := flowArms s c more
      let sent := flow s env reply
      let result := together (flowList s env pre ++ [sent] ++ tail ++ [rest])
        (union (tail.getLast?.getD {}).value rest.value)
      {result with transfers := (.reply op.key,[sent.value]) :: result.transfers}
end

def directKey (s : Flow) (c : Context) (n : String) (xs : List Expr) : Key :=
  (n,(flowList s c xs).map Uses.value)

def indirectKeys (s : Flow) (c : Context) (f : Expr) (xs : List Expr) : List Key :=
  s.indirect (flow s c f) (flowList s c xs)

private def analyze (m : Module) (s : Flow) (k : Key) : Uses :=
  match m.functions.find? (·.name == k.1) with
  | some d => flow s (context k.2) d.body
  | none => {}

def Covers (s : Flow) (k : Key) (u : Uses) : Prop :=
  u.value ⊆ s.returned k ∧ u.calls ⊆ s.keys ∧
    ∀ pair ∈ u.transfers, combine (s.atPort pair.1) pair.2 = s.atPort pair.1

def Complete (m : Module) (s : Flow) := ∀ k ∈ s.keys, Covers s k (analyze m s k)

instance (m : Module) (s : Flow) : Decidable (Complete m s) := by
  unfold Complete Covers
  infer_instance

private def extend (m : Module) (s : Flow) : Flow :=
  let work := s.keys.map fun k => (k,analyze m s k)
  let results := work.map fun (k,u) => (k,union (s.returned k) u.value)
  let writes := work.flatMap fun (_,u) => u.transfers
  let locations := (s.ports.map Prod.fst ++ writes.map Prod.fst).eraseDups
  let ports := locations.map fun p =>
    (p,writes.foldl (fun acc t => if t.1 == p then combine acc t.2 else acc) (s.atPort p))
  {keys := (s.keys ++ work.flatMap (fun (_,u) => u.calls)).eraseDups, results, ports}

structure Analysis (m : Module) (p : Plan m) where
  data : Flow
  start : p.startKey ∈ data.keys
  complete : Complete m data

private def search {m} (p : Plan m) (s : Flow) : Nat → Except String (Analysis m p)
  | 0 => .error "callback flow did not converge"
  | fuel+1 =>
    if h : p.startKey ∈ s.keys ∧ Complete m s then .ok ⟨s,h.1,h.2⟩
    else search p (extend m s) fuel

def analyzeGroup {m} (p : Plan m) : Except String (Analysis m p) :=
  search p {keys := [p.startKey]} (8 + 4 * (m.functions.length+1)^2)

/-- Every edge from a checked context has another checked context. -/
theorem Analysis.edge {m} {p : Plan m} (a : Analysis m p) {k : Key} {d : Defn}
    (seen : k ∈ a.data.keys) (found : m.functions.find? (·.name == k.1) = some d)
    {child} (ref : child ∈ (flow a.data (context k.2) d.body).calls) :
    child ∈ a.data.keys := by
  have h := (a.complete k seen).2.1
  rw [analyze,found] at h
  exact h ref

/-- A finite path can enter an indirect callee under a new set of
arguments, even when it visits a previously seen definition. -/
inductive Path {m : Module} (p : Plan m) (s : Flow) : Key → Prop where
  | start : Path p s p.startKey
  | call {parent child : Key} {d : Defn} :
    Path p s parent → m.functions.find? (·.name == parent.1) = some d →
    child ∈ (flow s (context parent.2) d.body).calls → Path p s child

theorem Analysis.reaches {m} {p : Plan m} (a : Analysis m p) {k : Key}
    (path : Path p a.data k) : k ∈ a.data.keys := by
  induction path with
  | start => exact a.start
  | call _ found ref ih => exact a.edge ih found ref

private theorem combine_right (xs ys : Facts) (i : Nat) :
    context ys i ⊆ context (combine xs ys) i := by
  induction xs generalizing ys i with
  | nil => simp [combine]
  | cons x xs ih =>
    cases ys with
    | nil => simp [context]
    | cons y ys =>
      cases i with
      | zero =>
        intro n mem
        simp [context,combine,union] at mem ⊢
        exact Or.inr mem
      | succ i => exact ih ys i

/-- Every inferred return and every callback transferred through a
capture, payload, reply or resumed answer is included at its destination.
This holds at the end of any finite path in the argument-sensitive graph. -/
theorem Analysis.values {m} {p : Plan m} (a : Analysis m p) {k : Key} {d : Defn}
    (path : Path p a.data k) (found : m.functions.find? (·.name == k.1) = some d) :
    let u := flow a.data (context k.2) d.body
    u.value ⊆ a.data.returned k ∧
      ∀ port xs, (port,xs) ∈ u.transfers → ∀ i, context xs i ⊆ context (a.data.atPort port) i := by
  have bound := a.complete k (a.reaches path)
  rw [analyze,found] at bound
  refine ⟨bound.1, ?_⟩
  intro port xs hit i
  have inclusion := combine_right (a.data.atPort port) xs i
  have fixed : combine (a.data.atPort port) xs = a.data.atPort port := bound.2.2 (port,xs) hit
  rwa [fixed] at inclusion

#print axioms Analysis.edge
#print axioms Analysis.reaches
#print axioms Analysis.values
end Risp.HandlerGroup
