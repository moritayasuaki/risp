import IORows

/-! Row variables denote the latent effects of function values in a formal.
Direct calls substitute the actuals' latent rows for the callee's variables.
Mutually recursive summaries are solved together over a finite set of facts. -/
namespace Risp.IOPolyRows
open IOCompiler IOEffects
open IORows (Row Rows Decls allEffects)

inductive Atom where
  | op (effect : Effect)
  | param (index : Nat)
  deriving DecidableEq, Repr, Inhabited

abbrev Scheme := List Atom

/-- Effects of evaluation and effects of invoking any function in its result. -/
structure Summary where
  run : Scheme
  latent : Scheme
  deriving DecidableEq, Repr, Inhabited

abbrev Table := String → Summary
abbrev AEnv := List (Nat × Scheme)

def concrete (r : Row) : Scheme := r.map Atom.op

def denote (actual : Nat → Row) (r : Scheme) : Row :=
  r.flatMap fun | .op e => [e] | .param i => actual i

theorem denote_mono (actual : Nat → Row) {a b : Scheme} (sub : a ⊆ b) :
    denote actual a ⊆ denote actual b := by
  intro e h
  obtain ⟨x,hx,he⟩ := List.mem_flatMap.mp h
  exact List.mem_flatMap.mpr ⟨x,sub hx,he⟩

def subst (actual : List Scheme) (r : Scheme) : Scheme :=
  r.flatMap fun | .op e => [.op e] | .param i => (actual[i]?).getD []

def formals (params : List Nat) : AEnv :=
  params.zipIdx.map fun (id,i) => (id,[.param i])

/-- A function item evaluates without issuing a request. Its signature can
therefore be instantiated at an indirect call exactly as at a direct call. -/
def functionItem : Expr → Option String
  | .fnVal name _ => some name
  | _ => none

theorem functionItem_some {e : Expr} {n : String} (found : functionItem e = some n) :
    ∃ ty, e = .fnVal n ty := by
  cases e <;> simp_all [functionItem]

def callSummary (callee : Summary) (args : Scheme × List Scheme) : Summary :=
  ⟨args.1 ++ subst args.2 callee.run, subst args.2 callee.latent⟩

mutual
def analyze (base : Rows) (table : Table) (env : AEnv) : Expr → Summary
  | .lit v => ⟨[], concrete ((IORows.valueTargets v).flatMap base)⟩
  | .fnVal n _ => ⟨[], concrete (base n)⟩
  | .close n _ args =>
    let a := analyzeArgs base table env args
    ⟨a.1, concrete (base n) ++ a.2.flatten⟩
  | .place i _ => ⟨[], (env.lookup i).getD []⟩
  | .pair a b =>
    let x := analyze base table env a
    let y := analyze base table env b
    ⟨x.run ++ y.run, x.latent ++ y.latent⟩
  | .branch c y n =>
    let cond := analyze base table env c
    let yes := analyze base table env y
    let no := analyze base table env n
    ⟨cond.run ++ (yes.run ++ no.run), yes.latent ++ no.latent⟩
  | .block e => analyze base table env e
  | .bind id _ a b =>
    let x := analyze base table env a
    let y := analyze base table ((id,x.latent)::env) b
    ⟨x.run ++ y.run, y.latent⟩
  | .dropThen a b =>
    let x := analyze base table env a
    let y := analyze base table env b
    ⟨x.run ++ y.run, y.latent⟩
  | .scalar _ args => ⟨(analyzeArgs base table env args).1, []⟩
  | .host op _ args =>
    let a := analyzeArgs base table env args
    ⟨.op op :: a.1, []⟩
  | .call n args => callSummary (table n) (analyzeArgs base table env args)
  | .invoke callee args =>
    let a := analyzeArgs base table env args
    match functionItem callee with
    | some n => callSummary (table n) a
    | none =>
      let f := analyze base table env callee
      ⟨f.run ++ (a.1 ++ f.latent), concrete allEffects⟩
def analyzeArgs (base : Rows) (table : Table) (env : AEnv) : Args → Scheme × List Scheme
  | .nil => ([], [])
  | .cons a as =>
    let x := analyze base table env a
    let xs := analyzeArgs base table env as
    (x.run ++ xs.1, x.latent :: xs.2)
end

def body (base : Rows) (table : Table) (d : Decl) : Summary :=
  analyze base table (formals d.params) d.body

def Closed (ds : Decls) (base : Rows) (table : Table) : Prop :=
  ∀ n d, ds.lookup n = some d →
    (body base table d).run ⊆ (table n).run ∧
    (body base table d).latent ⊆ (table n).latent

private def atoms (arity : Nat) : Scheme :=
  concrete allEffects ++ (List.range arity).map Atom.param

private abbrev Fact := String × Bool × Atom

private def possible (ds : Decls) : List Fact :=
  ds.flatMap fun (n,d) =>
    let rs := atoms d.params.length
    rs.map (n,false,·) ++ rs.map (n,true,·)

private def fromFacts (ds : Decls) (known : List Fact) : Table := fun n =>
  let rs := atoms (((ds.lookup n).map fun d => d.params.length).getD 0)
  ⟨rs.filter fun a => known.contains (n,false,a),
   rs.filter fun a => known.contains (n,true,a)⟩

private def derive (ds : Decls) (base : Rows) (known : List Fact) : List Fact :=
  let table := fromFacts ds known
  ds.flatMap fun (n,d) =>
    let s := body base table d
    s.run.map (n,false,·) ++ s.latent.map (n,true,·)

private def solveFacts (ds : Decls) (base : Rows) : List Fact :=
  IOEffectClosure.solve (possible ds) (derive ds base)

def solve (ds : Decls) (base : Rows) : Table := fromFacts ds (solveFacts ds base)

private theorem op_in_atoms (e : Effect) (arity : Nat) : .op e ∈ atoms arity := by
  apply List.mem_append_left
  apply List.mem_map_of_mem
  cases e <;> simp [allEffects]

private theorem concrete_in_atoms (r : Row) (arity : Nat) : concrete r ⊆ atoms arity := by
  intro a h
  obtain ⟨e,_,rfl⟩ := List.mem_map.mp h
  exact op_in_atoms _ _

private theorem subst_in_atoms {rs : List Scheme} {arity : Nat}
    (args : ∀ r ∈ rs, r ⊆ atoms arity) (r : Scheme) : subst rs r ⊆ atoms arity := by
  intro a h
  obtain ⟨e,_,hx⟩ := List.mem_flatMap.mp h
  cases e with
  | op e => have : a = .op e := List.mem_singleton.mp hx
            exact this ▸ op_in_atoms _ _
  | param i =>
    cases hi : rs[i]? with
    | none => simp [hi] at hx
    | some row => exact args row (List.mem_of_getElem? hi) (by simpa [hi] using hx)

private def EnvRange (arity : Nat) (env : AEnv) := ∀ kv ∈ env, kv.2 ⊆ atoms arity

private theorem found_mem [BEq α] [LawfulBEq α] {env : List (α × β)} {k : α} {v : β}
    (found : env.lookup k = some v) : (k,v) ∈ env := by
  obtain ⟨l,r,eqn,_⟩ := List.lookup_eq_some_iff.mp found
  rw [eqn]
  simp

section
variable (base : Rows) (table : Table) (arity : Nat)
mutual
private theorem analysis_range (env : AEnv) (hr : EnvRange arity env) (e : Expr) :
    (analyze base table env e).run ⊆ atoms arity ∧ (analyze base table env e).latent ⊆ atoms arity := by
  cases e with
  | lit | fnVal => exact ⟨List.nil_subset _, concrete_in_atoms _ _⟩
  | close n _ as =>
    obtain ⟨run, saved⟩ := arg_range env hr as
    exact ⟨run, List.append_subset.mpr ⟨concrete_in_atoms _ _, fun _ h => by
      obtain ⟨r,hr,hx⟩ := List.mem_flatten.mp h
      exact saved r hr hx⟩⟩
  | place id _ =>
    refine ⟨List.nil_subset _, ?_⟩
    cases h : env.lookup id with
    | none => simp [analyze,h]
    | some latent => simpa [analyze,h] using hr (id,latent) (found_mem h)
  | pair a b =>
    obtain ⟨ra,la⟩ := analysis_range env hr a
    obtain ⟨rb,lb⟩ := analysis_range env hr b
    exact ⟨List.append_subset.mpr ⟨ra,rb⟩,List.append_subset.mpr ⟨la,lb⟩⟩
  | branch c y n =>
    obtain ⟨ry,ly⟩ := analysis_range env hr y
    obtain ⟨rn,ln⟩ := analysis_range env hr n
    exact ⟨List.append_subset.mpr ⟨(analysis_range env hr c).1, List.append_subset.mpr ⟨ry,rn⟩⟩,
      List.append_subset.mpr ⟨ly,ln⟩⟩
  | block e => exact analysis_range env hr e
  | bind id _ a b =>
    obtain ⟨ra,la⟩ := analysis_range env hr a
    obtain ⟨rb,lb⟩ := analysis_range ((id,_)::env) (List.forall_mem_cons.mpr ⟨la,hr⟩) b
    exact ⟨List.append_subset.mpr ⟨ra,rb⟩,lb⟩
  | dropThen a b =>
    obtain ⟨rb,lb⟩ := analysis_range env hr b
    exact ⟨List.append_subset.mpr ⟨(analysis_range env hr a).1,rb⟩,lb⟩
  | scalar _ as => exact ⟨(arg_range env hr as).1, List.nil_subset _⟩
  | host op _ as =>
    exact ⟨List.cons_subset.mpr ⟨op_in_atoms _ _,(arg_range env hr as).1⟩,List.nil_subset _⟩
  | call n as =>
    obtain ⟨run,latents⟩ := arg_range env hr as
    exact ⟨List.append_subset.mpr ⟨run, subst_in_atoms latents _⟩, subst_in_atoms latents _⟩
  | invoke f as =>
    obtain ⟨run,latents⟩ := arg_range env hr as
    cases h : functionItem f with
    | some n =>
      simp only [analyze, h, callSummary]
      exact ⟨List.append_subset.mpr ⟨run, subst_in_atoms latents _⟩, subst_in_atoms latents _⟩
    | none =>
      simp only [analyze, h]
      obtain ⟨rf,lf⟩ := analysis_range env hr f
      exact ⟨List.append_subset.mpr ⟨rf,List.append_subset.mpr ⟨run,lf⟩⟩, concrete_in_atoms _ _⟩
private theorem arg_range (env : AEnv) (hr : EnvRange arity env) (as : Args) :
    (analyzeArgs base table env as).1 ⊆ atoms arity ∧
    ∀ r ∈ (analyzeArgs base table env as).2, r ⊆ atoms arity := by
  cases as with
  | nil => exact ⟨List.nil_subset _,by simp [analyzeArgs]⟩
  | cons a as =>
    obtain ⟨ra,la⟩ := analysis_range env hr a
    obtain ⟨rs,ls⟩ := arg_range env hr as
    exact ⟨List.append_subset.mpr ⟨ra,rs⟩,List.forall_mem_cons.mpr ⟨la,ls⟩⟩
end
end

private theorem body_range (base : Rows) (table : Table) (d : Decl) :
    (body base table d).run ⊆ atoms d.params.length ∧
    (body base table d).latent ⊆ atoms d.params.length := by
  apply analysis_range
  intro kv h
  obtain ⟨⟨id,i⟩,hidx,rfl⟩ := List.mem_map.mp h
  have bound : i < d.params.length := by simpa using List.snd_lt_of_mem_zipIdx hidx
  simp [atoms, bound]

private theorem derivations_in_range (ds : Decls) (base : Rows) (known : List Fact) :
    derive ds base known ⊆ possible ds := by
  intro f hf
  obtain ⟨⟨n,d⟩,mem,hf⟩ := List.mem_flatMap.mp hf
  apply List.mem_flatMap.mpr
  refine ⟨(n,d),mem,?_⟩
  obtain ⟨r,l⟩ := body_range base (fromFacts ds known) d
  cases List.mem_append.mp hf with
  | inl h =>
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact List.mem_append_left _ (List.mem_map_of_mem (r ha))
  | inr h =>
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
    exact List.mem_append_right _ (List.mem_map_of_mem (l ha))

/-- Saturation closes the immediate and latent summaries under every body's
transfer function, including mutually recursive calls. -/
theorem solve_closed (ds : Decls) (base : Rows) : Closed ds base (solve ds base) := by
  let facts := IOEffectClosure.solve (possible ds) (derive ds base)
  have closed : derive ds base facts ⊆ facts :=
    IOEffectClosure.closed _ _ (derivations_in_range ds base)
  intro n d found
  have mem := found_mem found
  obtain ⟨r,l⟩ := body_range base (solve ds base) d
  constructor
  · intro a h
    have ready : (n,false,a) ∈ derive ds base facts :=
      List.mem_flatMap.mpr ⟨(n,d),mem,List.mem_append_left _ (List.mem_map_of_mem h)⟩
    exact List.mem_filter.mpr ⟨by simpa [found] using r h, List.contains_iff_mem.mpr (closed ready)⟩
  · intro a h
    have ready : (n,true,a) ∈ derive ds base facts :=
      List.mem_flatMap.mpr ⟨(n,d),mem,List.mem_append_right _ (List.mem_map_of_mem h)⟩
    exact List.mem_filter.mpr ⟨by simpa [found] using l h, List.contains_iff_mem.mpr (closed ready)⟩

/-- A named callback may itself call more callbacks. Intersect the previous
unconditional bound with its scheme instantiated at arbitrary callback effects. -/
def stepBase (base : Rows) (table : Table) : Rows := fun n =>
  let maximum := denote (fun _ => allEffects) (table n).run
  (base n).filter maximum.contains

theorem mem_stepBase {base : Rows} {table : Table} {n : String} {op : Effect} :
    op ∈ stepBase base table n ↔
      op ∈ base n ∧ op ∈ denote (fun _ => allEffects) (table n).run := by
  simp [stepBase]

/-- Materialize one round's per-function bounds before consulting them at many
call sites in the next round. Unlisted names retain their original meaning. -/
private structure Cached where
  rows : List (String × Row)
  fallback : Rows

private def cache (names : List String) (f : Rows) : Cached :=
  ⟨names.map (fun n => (n, f n)), f⟩

private def Cached.get (c : Cached) (n : String) : Row :=
  match c.rows.lookup n with
  | some row => row
  | none => c.fallback n

private theorem cache_eq (names : List String) (f : Rows) : (cache names f).get = f := by
  funext n
  induction names with
  | nil => rfl
  | cons name rest ih =>
    by_cases eq : n = name
    · simp [cache, Cached.get, eq]
    · have h : (n == name) = false := beq_eq_false_iff_ne.mpr eq
      simpa [cache, Cached.get, List.lookup, h] using ih

private def refine (ds : Decls) (names : List String) : Nat → Cached → Cached
  | 0, base => base
  | fuel+1, base =>
    let facts := solveFacts ds base.get
    let next := cache names (stepBase base.get (fromFacts ds facts))
    if names.all (fun n => next.get n == base.get n) then base else refine ds names fuel next

/-- At most seven effects per name can disappear. Every changing round deletes
at least one. This bound also gives structural termination for arbitrary IR. -/
private def namedTable (ds : Decls) : Cached :=
  let names := ds.map Prod.fst
  let legacy := IORows.inferTable ds
  refine ds names (ds.length * allEffects.length) (cache names legacy.get)

def namedBase (ds : Decls) : Rows := (namedTable ds).get

private theorem refine_preserves (ds : Decls) (names : List String) (P : Rows → Prop)
    (step : ∀ base, P base → P (stepBase base (solve ds base))) (fuel : Nat) :
    ∀ base, P base.get → P (refine ds names fuel base).get := by
  induction fuel with
  | zero => exact fun _ h => h
  | succ i ih =>
    intro base valid
    simp only [refine]
    split
    · exact valid
    · apply ih
      rw [cache_eq]
      exact step base.get valid

/-- Any invariant of the initial unconditional rows that survives refinement
also holds of the unconditional bounds used for known function values. -/
theorem namedBase_preserves (ds : Decls) (P : Rows → Prop) (initial : P (IORows.infer ds))
    (step : ∀ base, P base → P (stepBase base (solve ds base))) : P (namedBase ds) := by
  unfold namedBase namedTable
  apply refine_preserves ds _ P step
  rwa [cache_eq]

def infer (ds : Decls) : Table :=
  let bounds := namedTable ds
  solve ds bounds.get

theorem infer_closed (ds : Decls) : Closed ds (namedBase ds) (infer ds) :=
  solve_closed ds (namedBase ds)

end Risp.IOPolyRows
