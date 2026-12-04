import IOPolyRows

/-! Staged effect schemes. Stage zero of an expression describes evaluation;
stage one describes invoking any callback in the result, and subsequent stages
repeat that operation. A variable names both an argument and one of its stages.
The computation only materializes the stages needed by the module's types. -/
namespace Risp.IOFactoryRows
open IOCompiler IOEffects
open IORows (Row Decls allEffects)

inductive Atom where
  | op (effect : Effect)
  | param (index stage : Nat)
  deriving DecidableEq, Repr, Inhabited

abbrev Scheme := List Atom
abbrev Summary := Nat → Scheme
abbrev Table := String → Summary
abbrev Base := String → Nat → Row
abbrev AEnv := List (Nat × Summary)

def concrete (r : Row) : Scheme := r.map Atom.op

def denote (ρ : Nat → Nat → Row) (r : Scheme) : Row :=
  r.flatMap fun | .op op => [op] | .param i k => ρ i k

theorem denote_mono (ρ : Nat → Nat → Row) {a b : Scheme} (sub : a ⊆ b) :
    denote ρ a ⊆ denote ρ b := by
  intro op h
  obtain ⟨x,hx,he⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨x,sub hx,he⟩

def subst (actual : List Summary) (r : Scheme) : Scheme :=
  r.flatMap fun | .op op => [.op op] | .param i k => ((actual[i]?).map (· k)).getD []

def mkSummary (run : Scheme) (later : Summary) : Summary
  | 0 => run
  | k+1 => later k

def latent (s : Summary) (k : Nat) : Scheme := s (k+1)

def formals (cap : Nat) (params : List Nat) : AEnv :=
  params.zipIdx.map fun (id,i) =>
    (id, fun k => if k < cap then [.param i k] else concrete allEffects)

def callSummary (f : Summary) (args : Scheme × List Summary) : Summary :=
  mkSummary (args.1 ++ subst args.2 (f 0)) (fun k => subst args.2 (f (k+1)))

/-- Captured operands are known at creation. The caller chooses the remaining
arguments later, including any callback values in those arguments. -/
def captureSubst (captured : List Summary) (r : Scheme) : Scheme :=
  r.flatMap fun
    | .op op => [.op op]
    | .param i k => ((captured[i]?).map (· k)).getD (concrete allEffects)

mutual
def analyze (base : Base) (templates : Table) (table : Table) (env : AEnv) : Expr → Summary
  | .lit v => mkSummary [] (fun k => concrete ((IORows.valueTargets v).flatMap (fun n => base n k)))
  | .fnVal n _ => mkSummary [] (fun k => concrete (base n k))
  | .close n _ caps =>
    let xs := analyzeArgs base templates table env caps
    mkSummary xs.1 (fun k => captureSubst xs.2 (templates n k))
  | .place i _ => mkSummary [] ((env.lookup i).getD (fun _ => []))
  | .pair a b =>
    let x := analyze base templates table env a
    let y := analyze base templates table env b
    fun k => x k ++ y k
  | .branch c y n =>
    let cond := analyze base templates table env c
    let yes := analyze base templates table env y
    let no := analyze base templates table env n
    mkSummary (cond 0 ++ (yes 0 ++ no 0)) (fun k => yes (k+1) ++ no (k+1))
  | .block e => analyze base templates table env e
  | .bind id _ a b =>
    let x := analyze base templates table env a
    let y := analyze base templates table ((id,latent x)::env) b
    mkSummary (x 0 ++ y 0) (latent y)
  | .dropThen a b =>
    let x := analyze base templates table env a
    let y := analyze base templates table env b
    mkSummary (x 0 ++ y 0) (latent y)
  | .scalar _ args => mkSummary (analyzeArgs base templates table env args).1 (fun _ => [])
  | .host op _ args =>
    let a := analyzeArgs base templates table env args
    mkSummary (.op op :: a.1) (fun _ => [])
  | .call name args => callSummary (table name) (analyzeArgs base templates table env args)
  | .invoke callee args =>
    let a := analyzeArgs base templates table env args
    match IOPolyRows.functionItem callee with
    | some n => callSummary (table n) a
    | none =>
      let f := analyze base templates table env callee
      mkSummary (f 0 ++ (a.1 ++ f 1)) (fun k => f (k+2))
def analyzeArgs (base : Base) (templates : Table) (table : Table) (env : AEnv) : Args → Scheme × List Summary
  | .nil => ([], [])
  | .cons a as =>
    let x := analyze base templates table env a
    let xs := analyzeArgs base templates table env as
    (x 0 ++ xs.1, latent x :: xs.2)
end

def body (cap : Nat) (base : Base) (templates : Table) (table : Table) (d : Decl) : Summary :=
  analyze base templates table (formals cap d.params) d.body

def Closed (cap : Nat) (ds : Decls) (base : Base) (templates : Table) (table : Table) : Prop :=
  ∀ name d, ds.lookup name = some d → ∀ ρ s,
    denote ρ (body cap base templates table d s) ⊆ denote ρ (table name s)

private abbrev Matrix (α : Type) := List (String × List α)

/-- For a name outside the matrix, stage zero of an attempted call fails
without effects. Higher stages of such a call are unobservable. -/
private def readTable (cap : Nat) (m : Matrix Scheme) (n : String) (stage : Nat) : Scheme :=
  if stage ≤ cap then (((m.lookup n).getD [])[stage]?).getD [] else concrete allEffects

private def atoms (cap arity : Nat) : Scheme :=
  concrete allEffects ++ (List.range arity).flatMap fun i => (List.range cap).map (.param i ·)

private def proposals (cap : Nat) (ds : Decls) (base : Base) (templates : Table) (m : Matrix Scheme) : Matrix Scheme :=
  ds.map fun (n,d) =>
    let out := body cap base templates (readTable cap m) d
    let permitted := atoms cap d.params.length
    (n, (List.range (cap+1)).map fun s => permitted.filter (out s).contains)

/-- Iterate from bottom. Each strict monotone step adds a (function, stage, atom)
fact. Checking the final table separately makes soundness independent of iteration
order or fuel and also handles raw IR with duplicate function definitions. -/
private def iterate (cap : Nat) (ds : Decls) (base : Base) (templates : Table) :
    Nat → Matrix Scheme → Matrix Scheme
  | 0, m => m
  | fuel+1, m =>
    let next := proposals cap ds base templates m
    if next == m then m else iterate cap ds base templates fuel next

private def accepts (cap : Nat) (ds : Decls) (base : Base) (templates : Table) (m : Matrix Scheme) : Bool :=
  ds.all fun (n,d) =>
    let table := readTable cap m
    let out := body cap base templates table d
    (List.range (cap+1)).all fun s => (out s).all (table n s).contains

private theorem top_covers (ρ : Nat → Nat → Row) (r : Scheme) :
    denote ρ r ⊆ denote ρ (concrete allEffects) := by
  intro op _
  have mem : op ∈ allEffects := by cases op <;> simp [allEffects]
  exact List.mem_flatMap.mpr ⟨.op op, List.mem_map.mpr ⟨op, mem, rfl⟩, List.mem_singleton_self _⟩

private theorem accepts_closed {cap ds base templates m} (ok : accepts cap ds base templates m = true) :
    Closed cap ds base templates (readTable cap m) := by
  intro name d found ρ s
  obtain ⟨left,right,eqn,_⟩ := List.lookup_eq_some_iff.mp found
  have mem : (name,d) ∈ ds := by rw [eqn]; simp
  by_cases within : s ≤ cap
  · have checked := List.all_eq_true.mp ok (name,d) mem
    have hs := List.all_eq_true.mp checked s (List.mem_range.mpr (by omega))
    exact denote_mono ρ (fun _ h => List.contains_iff_mem.mp (List.all_eq_true.mp hs _ h))
  · simpa [readTable,within] using top_covers ρ (body cap base templates (readTable cap m) d s)

private inductive Solved where
  | checked (rows : Matrix Scheme)
  | top
  deriving BEq

private def Solved.get (cap : Nat) : Solved → Table
  | .checked m => readTable cap m
  | .top => fun _ _ => concrete allEffects

private def solveTable (cap : Nat) (ds : Decls) (base : Base) (templates : Table) : Solved :=
  let size := ds.foldl (fun total (_,d) =>
    total + (cap+1) * (allEffects.length + d.params.length * cap)) 0
  let candidate := iterate cap ds base templates (size+1) []
  if accepts cap ds base templates candidate then .checked candidate else .top

def solve (cap : Nat) (ds : Decls) (base : Base) (templates : Table) : Table :=
  (solveTable cap ds base templates).get cap

theorem solve_closed (cap : Nat) (ds : Decls) (base : Base) (templates : Table) :
    Closed cap ds base templates (solve cap ds base templates) := by
  unfold solve solveTable
  dsimp only
  split
  next ok => exact accepts_closed ok
  next => exact fun _ _ _ ρ s => top_covers ρ _

def initialBase (ds : Decls) : Base := fun n s =>
  if s = 0 then IORows.infer ds n else allEffects

def stepBase (cap : Nat) (base : Base) (table : Table) : Base := fun n s =>
  if s < cap then
    (base n s).filter (denote (fun _ _ => allEffects) (table n s)).contains
  else base n s

theorem mem_stepBase {cap base table n s op} :
    op ∈ stepBase cap base table n s ↔
      op ∈ base n s ∧ (s < cap → op ∈ denote (fun _ _ => allEffects) (table n s)) := by
  by_cases h : s < cap <;> simp [stepBase,h]

private structure Cached where
  rows : Matrix Row
  fallback : Base

private def cache (cap : Nat) (names : List String) (base : Base) : Cached :=
  ⟨names.map (fun n => (n, (List.range cap).map (base n))), base⟩

private def Cached.get (c : Cached) (n : String) (s : Nat) : Row :=
  match (c.rows.lookup n).bind (·[s]?) with
  | some r => r
  | none => c.fallback n s

private theorem lookup_cache {names : List String} (f : String → α) (n : String) :
    (names.map (fun k => (k,f k))).lookup n = if n ∈ names then some (f n) else none := by
  induction names with
  | nil => simp
  | cons k ks ih =>
    by_cases h : n = k
    · simp [h]
    · simpa [List.lookup, beq_eq_false_iff_ne.mpr h, h] using ih

private theorem cache_eq (cap : Nat) (names : List String) (base : Base) :
    (cache cap names base).get = base := by
  funext n s
  simp only [cache,Cached.get,lookup_cache]
  by_cases mem : n ∈ names <;> by_cases within : s < cap <;>
    simp [mem, within]

/-- Templates from an earlier sound round can be specialized when a closure is
created. In particular a captured callback keeps its factory argument's row. -/
private structure Approx where
  plain : Cached
  templates : Solved

private def refine (cap : Nat) (ds : Decls) (names : List String) : Nat → Approx → Approx
  | 0, b => b
  | fuel+1, b =>
    let result := solveTable cap ds b.plain.get (b.templates.get cap)
    let next := cache cap names (stepBase cap b.plain.get (result.get cap))
    if next.rows == b.plain.rows && result == b.templates then b
    else refine cap ds names fuel ⟨next,result⟩

private def namedTable (cap : Nat) (ds : Decls) : Approx :=
  let names := ds.map Prod.fst
  let legacy := IORows.inferTable ds
  let start := cache cap names (fun n s => if s = 0 then legacy.get n else allEffects)
  refine cap ds names (ds.length * cap * allEffects.length + ds.length + 1) ⟨start,.top⟩

def namedBase (cap : Nat) (ds : Decls) : Base := (namedTable cap ds).plain.get

def namedTemplates (cap : Nat) (ds : Decls) : Table := (namedTable cap ds).templates.get cap

private theorem refine_preserves (cap : Nat) (ds : Decls) (names : List String)
    (P : Base → Table → Prop)
    (step : ∀ b t, P b t → P (stepBase cap b (solve cap ds b t)) (solve cap ds b t)) (fuel : Nat) :
    ∀ b : Approx, P b.plain.get (b.templates.get cap) →
      P (refine cap ds names fuel b).plain.get ((refine cap ds names fuel b).templates.get cap) := by
  induction fuel with
  | zero => exact fun _ h => h
  | succ _ ih =>
    intro b valid
    simp only [refine]
    split
    · exact valid
    · apply ih
      dsimp only
      rw [cache_eq]
      exact step _ _ valid

theorem namedBase_preserves (cap : Nat) (ds : Decls) (P : Base → Table → Prop)
    (initial : P (initialBase ds) (fun _ _ => concrete allEffects))
    (step : ∀ b t, P b t → P (stepBase cap b (solve cap ds b t)) (solve cap ds b t)) :
    P (namedBase cap ds) (namedTemplates cap ds) := by
  unfold namedBase namedTemplates namedTable
  apply refine_preserves cap ds _ P _ _ _ _
  · exact step
  · dsimp only
    rwa [cache_eq]

def infer (cap : Nat) (ds : Decls) : Table :=
  let b := namedTable cap ds
  (solveTable cap ds b.plain.get (b.templates.get cap)).get cap

theorem infer_closed (cap : Nat) (ds : Decls) :
    Closed cap ds (namedBase cap ds) (namedTemplates cap ds) (infer cap ds) := solve_closed cap ds _ _

end Risp.IOFactoryRows
