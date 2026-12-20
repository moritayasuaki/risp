import HandlerGroupSyntax

/-! Discover the callback constructors reachable from one entry, including
functions referenced through other callbacks and recursive back edges.
Keep the lexical closure view separate from stack argument unpacking. -/
namespace Risp.HandlerGroup
open IOCompiler (Val packClosure)
open IOFront (Ty)

abbrev Call := String × List Val

/-- A direct reference adds code to the reachable set. Only a value
reference also adds an indirect target with its public signature. -/
abbrev Edge := String × Option Ty
abbrev Pool := List Edge

mutual
  def references : Expr → Pool
    | .lit _ | .localVar _ => []
    | .fnVal name ty _ => [(name,some ty)]
    | .lambda site _ ps r _ => [(lambdaName site,some (.fnTy ps r))]
    | .op _ _ xs | .block xs => referencesList xs
    | .call name _ xs => (name,none) :: referencesList xs
    | .invoke _ target xs => references target ++ referencesList xs
    | .branch test yes no => references test ++ references yes ++ references no
    | .letIn _ _ value rest => references value ++ references rest
    | .perform _ _ args => referencesList args
    | .handle body arms _ => references body ++ referencesArms arms
  def referencesArms : List Arm → Pool
    | [] => []
    | .mk _ _ pre reply post _ _ :: more =>
      referencesList pre ++ references reply ++ referencesList post ++ referencesArms more
  def referencesList : List Expr → Pool
    | [] => []
    | x :: xs => references x ++ referencesList xs
end

def targets (pool : Pool) (ty : Ty) : List String :=
  pool.filterMap fun (name,t) => if t = some ty then some name else none

theorem target_iff {p : Pool} {ty name} :
    name ∈ targets p ty ↔ (name, some ty) ∈ p := by
  constructor
  · intro h
    obtain ⟨⟨n,t⟩,mem,eq⟩ := List.mem_filterMap.mp h
    dsimp only at eq
    split at eq
    · cases eq
      subst t
      exact mem
    · contradiction
  · exact fun mem => List.mem_filterMap.mpr ⟨(name,some ty),mem,by simp⟩

def Defn.signature (d : Defn) := Ty.fnTy d.params d.result

/-- An external Fn argument can be any named definition of the required
type. Internally a function becomes a callback only via fn-val or lambda. -/
def inputs (m : Module) (d : Defn) : List (String × Ty) :=
  (m.defs.filter fun f => f.generics.isEmpty && d.params.contains f.signature).map fun f => (f.name,f.signature)

def seeds (m : Module) (root : Defn) : Pool :=
  (root.name,none) :: (inputs m root).map fun (name,ty) => (name,some ty)

private def expand (defs : List Defn) (p : Pool) : Pool :=
  (p ++ defs.flatMap fun d =>
    if (p.map Prod.fst).contains d.name then references d.body else []).eraseDups

/-- A finite certificate. Reachability propagates through bodies of
lambdas too, even though creating the closure performs no body effects. -/
structure Plan (m : Module) where
  root : Defn
  pool : Pool
  start : seeds m root ⊆ pool
  covers : ∀ f ∈ m.functions, f.name ∈ pool.map Prod.fst → references f.body ⊆ pool

def plan (m : Module) (d : Defn) : Except String (Plan m) :=
  let ds := m.functions
  let p := (List.range ds.length).foldl (fun p _ => expand ds p) (seeds m d)
  if h : seeds m d ⊆ p ∧ ∀ f ∈ m.functions, f.name ∈ p.map Prod.fst → references f.body ⊆ p
  then .ok ⟨d,p,h.1,h.2⟩
  else .error "incomplete recursive callback graph"

/-- Paths start at the entry or one of its external function arguments.
A path can pass through any combination of direct references and function
constructors, including recursive edges and nested closure bodies. -/
inductive Reachable (m : Module) (root : Defn) : Edge → Prop where
  | seed {e} : e ∈ seeds m root → Reachable m root e
  | step {d : Defn} {ty e} : d ∈ m.functions → Reachable m root (d.name,ty) →
      e ∈ references d.body → Reachable m root e

theorem Plan.includes {m} (p : Plan m) {e} (path : Reachable m p.root e) :
    e ∈ p.pool := by
  induction path with
  | seed init => exact p.start init
  | step decl _ ref ih => exact p.covers _ decl (List.mem_map_of_mem ih) ref

theorem Plan.constructor_target {m} (p : Plan m) {d : Defn} (decl : d ∈ m.functions)
    (seen : d.name ∈ p.pool.map Prod.fst) {name ty}
    (site : (name,some ty) ∈ references d.body) : name ∈ targets p.pool ty :=
  target_iff.mpr (p.covers d decl seen site)

theorem Plan.input_target {m} (p : Plan m) {name ty}
    (arg : (name,ty) ∈ inputs m p.root) : name ∈ targets p.pool ty :=
  target_iff.mpr (p.start (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨(name,ty),arg,rfl⟩)))

/-- The source reads a closure as a lexical name and an environment.
Values that are not functions have no such decomposition. -/
def lexicalClosure : Val → Option Call
  | .fnVal name => some (name,[])
  | .closed f x => (lexicalClosure f).map fun (n,xs) => (n,xs ++ [x])
  | _ => none

def lexicalApply (fn : Val) (args : List Val) : Option Call :=
  (lexicalClosure fn).map fun (name,captured) => (name,captured ++ args)

/-- The target peels captures off the outside, prepending one actual
argument at a time. No lookup or invocation occurs while packing. -/
def stackApply : Val → List Val → Option Call
  | .fnVal name, args => some (name,args)
  | .closed fn saved, args => stackApply fn (saved :: args)
  | _, _ => none

theorem unpack_equivalent (f : Val) (args : List Val) :
    stackApply f args = lexicalApply f args := by
  induction f generalizing args with
  | closed fn saved ih _ =>
    rw [stackApply, ih]
    cases h : lexicalClosure fn <;> simp [lexicalApply, lexicalClosure, h]
  | _ => rfl

private theorem unpack_fold (xs : List Val) (f : Val) (args : List Val) :
    stackApply (xs.foldl Val.closed f) args = stackApply f (xs ++ args) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, ih]; rfl

theorem unpack_captures (name : String) (xs args : List Val) :
    stackApply (packClosure name xs) args = some (name,xs ++ args) := by
  rw [packClosure, unpack_fold]
  rfl

#print axioms Plan.includes
#print axioms Plan.constructor_target
#print axioms unpack_equivalent
#print axioms unpack_captures
end Risp.HandlerGroup
