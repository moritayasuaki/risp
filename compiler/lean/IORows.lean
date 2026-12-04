import IOEffectClosure
import IOObservations
import IOCEK

/-! Closed-module may-effect rows. An indirect invocation includes the rows of
all function items whose addresses occur in the module. A value invariant
tracks this set through parameters, returns, pairs and local environments. -/
namespace Risp.IORows
open IOCompiler IOEffects

abbrev Row := List Effect
abbrev Rows := String → Row
abbrev Decls := List (String × Decl)
private abbrev Fact := String × Effect

abbrev allEffects : Row := Effect.all

def valueTargets : Val → List String
  | .fnVal name => [name]
  | .pair a b | .closed a b => valueTargets a ++ valueTargets b
  | _ => []

mutual
def exprTargets : Expr → List String
  | .lit v => valueTargets v
  | .fnVal name _ => [name]
  | .close name _ args => name :: argTargets args
  | .place .. => []
  | .pair a b | .bind _ _ a b | .dropThen a b => exprTargets a ++ exprTargets b
  | .branch c y n => exprTargets c ++ (exprTargets y ++ exprTargets n)
  | .block e => exprTargets e
  | .scalar _ args | .host _ _ args | .call _ args => argTargets args
  | .invoke f args => exprTargets f ++ argTargets args
def argTargets : Args → List String
  | .nil => []
  | .cons a as => exprTargets a ++ argTargets as
end

def addressTaken (ds : Decls) : List String :=
  (ds.flatMap fun (_,d) => exprTargets d.body).eraseDups

mutual
def needed (calls : Rows) (indirect : Row) : Expr → Row
  | .lit _ | .place .. | .fnVal .. => []
  | .scalar _ args | .close _ _ args => neededArgs calls indirect args
  | .pair a b | .bind _ _ a b | .dropThen a b => needed calls indirect a ++ needed calls indirect b
  | .branch c y n => needed calls indirect c ++ (needed calls indirect y ++ needed calls indirect n)
  | .block e => needed calls indirect e
  | .host op _ args => op :: neededArgs calls indirect args
  | .call name args => calls name ++ neededArgs calls indirect args
  | .invoke f args => indirect ++ (needed calls indirect f ++ neededArgs calls indirect args)
def neededArgs (calls : Rows) (indirect : Row) : Args → Row
  | .nil => []
  | .cons a as => needed calls indirect a ++ neededArgs calls indirect as
end

private def indirectRow (targets : List String) (rows : Rows) : Row :=
  let effects := targets.flatMap rows
  allEffects.filter effects.contains

private theorem mem_indirect {targets : List String} {rows : Rows} {n : String}
    (hn : n ∈ targets) : rows n ⊆ indirectRow targets rows := by
  intro op hop
  have hall := Effect.mem_all op
  exact List.mem_filter.mpr ⟨hall, List.contains_iff_mem.mpr (List.mem_flatMap.mpr ⟨n, hn, hop⟩)⟩

private def factsRow (known : List Fact) (name : String) : Row :=
  allEffects.filter fun op => known.contains (name,op)

@[simp] private theorem mem_factsRow {op : Effect} {name : String} {known : List Fact} :
    op ∈ factsRow known name ↔ (name,op) ∈ known := by
  simp [factsRow]

private def possible (ds : Decls) : List Fact :=
  ds.flatMap fun (name, _) => allEffects.map (name, ·)

private def derive (ds : Decls) (targets : List String) (known : List Fact) : List Fact :=
  let rows := factsRow known
  let indirect := indirectRow targets rows
  ds.flatMap fun (name, d) =>
    (allEffects.filter (needed rows indirect d.body).contains).map (name, ·)

private theorem mem_derive {ds : Decls} {targets : List String} {known : List Fact}
    {name : String} {op : Effect} :
    (name, op) ∈ derive ds targets known ↔
    ∃ d, (name,d) ∈ ds ∧ op ∈ needed (factsRow known) (indirectRow targets (factsRow known)) d.body := by
  constructor
  · intro h
    obtain ⟨⟨n,d⟩,mem,hx⟩ := List.mem_flatMap.mp h
    obtain ⟨e,he,eq⟩ := List.mem_map.mp hx
    cases eq
    exact ⟨d,mem,List.contains_iff_mem.mp (List.mem_filter.mp he).2⟩
  · rintro ⟨d,mem,hx⟩
    apply List.mem_flatMap.mpr
    exact ⟨(name,d),mem,List.mem_map.mpr
      ⟨op,List.mem_filter.mpr ⟨Effect.mem_all _, List.contains_iff_mem.mpr hx⟩,rfl⟩⟩

private def solution (ds : Decls) :=
  IOEffectClosure.solve (possible ds) (derive ds (addressTaken ds))

/-- A completed saturation can serve several named row lookups. -/
structure InferredTable where
  private facts : List (String × Effect)

def inferTable (ds : Decls) : InferredTable := ⟨solution ds⟩

def InferredTable.get (t : InferredTable) (name : String) : Row := factsRow t.facts name

/-- The least closed table for the module's direct and address-taken call edges. -/
def infer (ds : Decls) : Rows := (inferTable ds).get

def Closed (ds : Decls) (rows : Rows) : Prop :=
  ∀ name d, (name,d) ∈ ds → needed rows (indirectRow (addressTaken ds) rows) d.body ⊆ rows name

theorem infer_is_closed (ds : Decls) : Closed ds (infer ds) := by
  have inRange : ∀ known, derive ds (addressTaken ds) known ⊆ possible ds := by
    rintro known ⟨name,op⟩ hx
    obtain ⟨d,hd,_⟩ := mem_derive.mp hx
    exact List.mem_flatMap.mpr ⟨(name,d),hd,List.mem_map.mpr ⟨op,Effect.mem_all _,rfl⟩⟩
  have close := IOEffectClosure.closed _ _ inRange
  intro name d mem op hop
  exact mem_factsRow.mpr (close (mem_derive.mpr ⟨d,mem,hop⟩))

private theorem append_mono {a b c d : Row} (h : a ⊆ b) (k : c ⊆ d) : a ++ c ⊆ b ++ d := by
  intro x mem
  exact List.mem_append.mpr ((List.mem_append.mp mem).imp (fun m => h m) (fun m => k m))

section
variable {before after : Rows} {x y : Row}

mutual
private theorem needed_mono (mr : ∀ n, before n ⊆ after n) (mi : x ⊆ y) (e : Expr) :
    needed before x e ⊆ needed after y e := by
  cases e with
  | lit | fnVal | place => exact List.Subset.refl _
  | block a => exact needed_mono mr mi a
  | pair a b | bind _ _ a b | dropThen a b =>
    exact append_mono (needed_mono mr mi a) (needed_mono mr mi b)
  | branch a b c =>
    exact append_mono (needed_mono mr mi a) (append_mono (needed_mono mr mi b) (needed_mono mr mi c))
  | scalar _ as | close _ _ as => exact neededArgs_mono mr mi as
  | host op _ as => exact List.cons_subset_cons _ (neededArgs_mono mr mi as)
  | call n as => exact append_mono (mr n) (neededArgs_mono mr mi as)
  | invoke f as => exact append_mono mi (append_mono (needed_mono mr mi f) (neededArgs_mono mr mi as))
private theorem neededArgs_mono (mr : ∀ n, before n ⊆ after n) (mi : x ⊆ y) (as : Args) :
    neededArgs before x as ⊆ neededArgs after y as := by
  cases as with
  | nil => exact List.Subset.refl _
  | cons e rest => exact append_mono (needed_mono mr mi e) (neededArgs_mono mr mi rest)
end
end

/-- Every closed assignment contains the computed row. This is leastness for
the conservative closed-module call graph; an untaken branch can still add an effect. -/
theorem infer_least (ds : Decls) (rows : Rows) (ok : Closed ds rows) (name : String) :
    infer ds name ⊆ rows name := by
  let targets := addressTaken ds
  let allowed := fun (f : Fact) => f.2 ∈ rows f.1
  have stepOk (known : List Fact) (hk : ∀ f ∈ known, allowed f) :
      ∀ f ∈ derive ds targets known, allowed f := by
    have mr : ∀ n, factsRow known n ⊆ rows n :=
      fun n op h => hk (n,op) (mem_factsRow.mp h)
    have mi : indirectRow targets (factsRow known) ⊆ indirectRow targets rows := by
      intro op h
      obtain ⟨n,mem,hop⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp (List.mem_filter.mp h).2)
      exact mem_indirect mem (mr n hop)
    rintro ⟨n,op⟩ h
    obtain ⟨decl,mem,eff⟩ := mem_derive.mp h
    exact ok n decl mem (needed_mono mr mi decl.body eff)
  intro op h
  exact IOEffectClosure.least _ _ allowed stepOk (name,op) (mem_factsRow.mp h)

/-- Every request lies in the row, and every successful result satisfies post.
A failing or diverging computation can already have issued requests. -/
def Bounds (row : Row) (post : α → Prop) : Tree α → Prop
  | .done a => post a
  | .failed _ | .cutoff => True
  | .ask q k _ => q.effect ∈ row ∧ ∀ reply, Bounds row post (k reply)

abbrev Within (row : Row) (t : Tree α) := Bounds row (fun _ => True) t

theorem bounds_bind {p : α → Prop} {u : β → Prop} {t : Tree α} {f : α → Tree β}
    (ht : Bounds row p t) (hf : ∀ x, p x → Bounds row u (f x)) : Bounds row u (t.bind f) := by
  induction t with
  | done x => exact hf x ht
  | cutoff | failed => trivial
  | ask q k site ih => exact ⟨ht.1, fun r => ih r (ht.2 r)⟩

theorem widen {r s : Row} {post more : α → Prop} (sub : r ⊆ s)
    (imp : ∀ x, post x → more x) (t : Tree α) (ht : Bounds r post t) : Bounds s more t := by
  induction t with
  | done x => exact imp x ht
  | failed | cutoff => trivial
  | ask q k site ih => exact ⟨sub ht.1, fun v => ih v (ht.2 v)⟩

abbrev ValidVal (targets : List String) (v : Val) := valueTargets v ⊆ targets
abbrev ValidArgs (targets : List String) (args : List Val) := ∀ v ∈ args, ValidVal targets v
private abbrev ValidEnv (targets : List String) (env : Env) :=
  ∀ entry ∈ env, ValidVal targets entry.2

theorem valid_closure_environment {targets : List String} (fn : Val) (vs : List Val)
    (code : ValidVal targets fn) (args : ValidArgs targets vs) :
    ValidVal targets (vs.foldl Val.closed fn) := by
  induction vs generalizing fn with
  | nil => exact code
  | cons v vs ih =>
    have parts := List.forall_mem_cons.mp args
    exact ih (.closed fn v) (List.append_subset.mpr ⟨code,parts.1⟩) parts.2

/-- Applying a closure supplies its saved values before the explicit arguments.
All code addresses in that environment must belong to the same module. -/
theorem applyFn_bounds {targets : List String} {row : Row} {post : Val → Prop} {d : Dispatch}
    (v : Val) (vs : List Val) (valid : ValidVal targets v) (args : ValidArgs targets vs)
    (calls : ∀ n ∈ valueTargets v, ∀ actuals, ValidArgs targets actuals →
      Bounds row post (d n actuals)) : Bounds row post (applyFn d v vs) := by
  induction v generalizing vs with
  | fnVal name => exact calls name (by simp [valueTargets]) vs args
  | closed fn saved ih _ =>
    have hs := List.append_subset.mp valid
    apply ih (saved :: vs) hs.1 (List.forall_mem_cons.mpr ⟨hs.2, args⟩)
    exact fun n hn => calls n (List.mem_append_left _ hn)
  | _ => trivial

private theorem project_bounds (row : Row) (targets : List String) (v : Val) (p : List Nat)
    (ok : ValidVal targets v) : Bounds row (ValidVal targets) (project v p) := by
  fun_induction project <;> simp_all [Bounds, ValidVal, valueTargets, List.append_subset]

private theorem lookup_bounds (row : Row) (targets : List String) (env : Env) (id : Nat)
    (path : List Nat) (ok : ValidEnv targets env) :
    Bounds row (ValidVal targets) (IOCompiler.lookup env id path) := by
  unfold IOCompiler.lookup
  split
  next v found =>
    obtain ⟨before,after,eqn,_⟩ := List.lookup_eq_some_iff.mp found
    exact project_bounds row targets v path (ok (id,v) (by rw [eqn]; simp))
  · trivial

private theorem deliver_bounds (site : HostSite) (q : Request) (neutral : Val) (encode : Reply q → Val)
    (row : Row) (targets : List String) (effect : q.effect ∈ row)
    (empty : ValidVal targets neutral) (good : ∀ r, ValidVal targets (encode r)) :
    Bounds row (ValidVal targets) (deliver site q neutral encode) := by
  unfold deliver
  split
  · refine ⟨effect, ?_⟩
    intro reply
    cases reply with
    | error => simpa [Bounds, tagged, ValidVal, valueTargets] using empty
    | ok r => simpa [Bounds, tagged, ValidVal, valueTargets] using good r
  · exact ⟨effect,good⟩

theorem scalar_bounds (row : Row) (op : ScalarOp) (vs : List Val) (targets : List String) :
    Bounds row (ValidVal targets) (evalScalar op vs) := by
  unfold evalScalar
  split
  next x _ => cases x <;> exact List.nil_subset _
  next => trivial

theorem prim_bounds (row : Row) (op : Effect) (h : op ∈ row) (site : HostSite)
    (args : List Val) (targets : List String) : Bounds row (ValidVal targets) (primitive site op args) := by
  unfold primitive
  split <;> first
    | trivial
    | apply deliver_bounds <;> first | exact h | simp [optionalText, processValue, fileInfoValue, pipelineValue, ValidVal, valueTargets]

private abbrev ValidDispatch (targets : List String) (rs : Rows) (d : Dispatch) :=
  ∀ name vs, ValidArgs targets vs → Bounds (rs name) (ValidVal targets) (d name vs)

section
variable (targets : List String) (rs : Rows) (d : Dispatch)
  (row : Row)


mutual
private theorem expr_bounds (hd : ValidDispatch targets rs d) (env : Env) (henv : ValidEnv targets env) (e : Expr)
    (refs : exprTargets e ⊆ targets) (sub : needed rs (indirectRow targets rs) e ⊆ row) :
    Bounds row (ValidVal targets) (evalExpr d env e) := by
  cases e with
  | lit | fnVal => exact refs
  | close name _ as =>
    have parts := List.cons_subset.mp refs
    apply bounds_bind (args_bounds hd env henv as parts.2 sub)
    intro vs hvs
    exact valid_closure_environment (.fnVal name) vs (by simpa [ValidVal, valueTargets] using parts.1) hvs
  | place => exact lookup_bounds row targets env _ _ henv
  | pair a b =>
    simp only [needed, exprTargets, List.append_subset] at refs sub
    exact bounds_bind (expr_bounds hd env henv a refs.1 sub.1) fun x hx =>
      bounds_bind (expr_bounds hd env henv b refs.2 sub.2) fun y hy => List.append_subset.mpr ⟨hx,hy⟩
  | branch c y n =>
    simp only [needed, exprTargets, List.append_subset] at refs sub
    apply bounds_bind (expr_bounds hd env henv c refs.1 sub.1)
    intro v _
    cases v with
    | boolean b => cases b
                   · exact expr_bounds hd env henv n refs.2.2 sub.2.2
                   · exact expr_bounds hd env henv y refs.2.1 sub.2.1
    | _ => trivial
  | block e => exact expr_bounds hd env henv e refs sub
  | bind i ty a b =>
    simp only [needed, exprTargets, List.append_subset] at refs sub
    apply bounds_bind (expr_bounds hd env henv a refs.1 sub.1)
    intro v hv
    apply expr_bounds hd ((i,v)::env) _ b refs.2 sub.2
    exact List.forall_mem_cons.mpr ⟨hv,henv⟩
  | dropThen a b =>
    simp only [needed, exprTargets, List.append_subset] at refs sub
    exact bounds_bind (expr_bounds hd env henv a refs.1 sub.1) fun _ _ =>
      expr_bounds hd env henv b refs.2 sub.2
  | scalar op args =>
    exact bounds_bind (args_bounds hd env henv args refs sub) fun vs _ => scalar_bounds row op vs targets
  | host op site args =>
    simp only [needed, List.cons_subset] at sub
    exact bounds_bind (args_bounds hd env henv args refs sub.2) fun vs _ =>
      prim_bounds row op sub.1 site vs targets
  | call name args =>
    simp only [needed, List.append_subset] at sub
    exact bounds_bind (args_bounds hd env henv args refs sub.2) fun vs hvs =>
      widen sub.1 (fun _ h => h) _ (hd name vs hvs)
  | invoke f args =>
    simp only [needed, exprTargets, List.append_subset] at refs sub
    apply bounds_bind (expr_bounds hd env henv f refs.1 sub.2.1)
    intro v hv
    apply bounds_bind (args_bounds hd env henv args refs.2 sub.2.2)
    intro vs hvs
    apply applyFn_bounds v vs hv hvs
    intro n member actuals valid
    exact widen ((mem_indirect (hv member)).trans sub.1) (fun _ h => h) _ (hd n actuals valid)
private theorem args_bounds (hd : ValidDispatch targets rs d) (env : Env) (henv : ValidEnv targets env) (args : Args)
    (refs : argTargets args ⊆ targets) (sub : neededArgs rs (indirectRow targets rs) args ⊆ row) :
    Bounds row (ValidArgs targets) (evalArgs d env args) := by
  cases args with
  | nil => exact fun v hv => False.elim (List.not_mem_nil hv)
  | cons a as =>
    simp only [neededArgs, argTargets, List.append_subset] at refs sub
    exact bounds_bind (expr_bounds hd env henv a refs.1 sub.1) fun v hv =>
      bounds_bind (args_bounds hd env henv as refs.2 sub.2) fun vs hvs => List.forall_mem_cons.mpr ⟨hv,hvs⟩
end
end

private theorem infer_closed (ds : Decls) (name : String) (d : Decl) (found : ds.lookup name = some d) :
    needed (infer ds) (indirectRow (addressTaken ds) (infer ds)) d.body ⊆ infer ds name := by
  obtain ⟨before,after,eqn,_⟩ := List.lookup_eq_some_iff.mp found
  exact infer_is_closed ds name d (by rw [eqn]; simp)

theorem program_targets (ds : Decls) (name : String) (d : Decl) (found : ds.lookup name = some d) :
    exprTargets d.body ⊆ addressTaken ds := by
  obtain ⟨before,after,eqn,_⟩ := List.lookup_eq_some_iff.mp found
  have mem : (name,d) ∈ ds := by rw [eqn]; simp
  intro n hn
  exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨(name,d),mem,hn⟩)

/-- Along every host reply path, invocation stays in its row and any returned
function pointer originates in the module (or an admissible entry argument).
The invariant descends into pairs. A portable entry supplies no pointers. -/
theorem sound_provenance (ds : Decls) (depth : Nat) (name : String) (args : List Val)
    (valid : ValidArgs (addressTaken ds) args) :
    Bounds (infer ds name) (ValidVal (addressTaken ds)) (source (fun n => ds.lookup n) depth name args) := by
  induction depth generalizing name args with
  | zero => trivial
  | succ n ih =>
    simp only [source]
    split
    · trivial
    next d found =>
      split
      · exact expr_bounds (addressTaken ds) (infer ds) _ _ ih _ (fun entry he => by
          exact valid entry.2 (List.of_mem_zip he).2) d.body
          (program_targets ds name d found) (infer_closed ds name d found)
      · trivial

/-- Sound for every unfolding and reply, including host failures. -/
theorem sound_infer (ds : Decls) (depth : Nat) (name : String) (args : List Val)
    (valid : ValidArgs (addressTaken ds) args) :
    Within (infer ds name) (source (fun n => ds.lookup n) depth name args) :=
  widen (fun _ h => h) (fun _ _ => True.intro) _ (sound_provenance ds depth name args valid)

theorem sound_native (ds : Decls) (depth : Nat) (name : String) (args : List Val)
    (valid : ValidArgs (addressTaken ds) args) :
    Within (infer ds name) (native (compileProgram (fun n => ds.lookup n)) depth name args) := by
  rw [native_eq_source]
  exact sound_infer ds depth name args valid

open IOCompiler.Observation

theorem events_within {row : Row} (h : Handler σ) (t : Tree α) (s : σ) (ok : Within row t) :
    ∀ event ∈ (observe h t s).events, event.request.effect ∈ row := by
  induction t generalizing s with
  | done | cutoff | failed => simp [observe]
  | ask q k site ih =>
    cases step : h q s with
    | mk answer next =>
      cases answer with
      | error reason => simpa [observe, step] using ok.1
      | ok reply =>
        simpa [observe, step] using And.intro ok.1 (ih reply next (ok.2 reply))

theorem observed_infer (ds : Decls) (depth : Nat) (name : String) (args : List Val)
    (valid : ValidArgs (addressTaken ds) args) (h : Handler σ) (s : σ) :
    ∀ event ∈ (observe h (source (fun n => ds.lookup n) depth name args) s).events,
      event.request.effect ∈ infer ds name :=
  events_within h _ s (sound_infer ds depth name args valid)

theorem observed_cek (ds : Decls) (depth : Nat) (name : String) (args : List Val)
    (valid : ValidArgs (addressTaken ds) args) (h : Handler σ) (s : σ) :
    ∀ event ∈ (observe h (IOCEK.invoke (fun n => ds.lookup n) depth name args) s).events,
      event.request.effect ∈ infer ds name := by
  rw [IOCEK.invoke_eq_source]
  exact observed_infer ds depth name args valid h s

theorem observed_native (ds : Decls) (depth : Nat) (name : String) (args : List Val)
    (valid : ValidArgs (addressTaken ds) args) (h : Handler σ) (s : σ) :
    ∀ event ∈ (observe h (native (compileProgram (fun n => ds.lookup n)) depth name args) s).events,
      event.request.effect ∈ infer ds name :=
  events_within h _ s (sound_native ds depth name args valid)

/-- An empty inferred row guarantees that invocation leaves any host's state intact. -/
theorem empty_row_preserves_host (ds : Decls) (depth : Nat) (name : String) (args : List Val)
    (valid : ValidArgs (addressTaken ds) args) (pureRow : infer ds name = []) (h : Handler σ) (s : σ) :
    let report := observe h (source (fun n => ds.lookup n) depth name args) s
    report.events = [] ∧ report.state = s := by
  have hw := sound_infer ds depth name args valid
  rw [pureRow] at hw
  cases ht : source (fun n => ds.lookup n) depth name args with
  | done | failed | cutoff => exact ⟨rfl, rfl⟩
  | ask q k site => rw [ht] at hw; exact False.elim (List.not_mem_nil hw.1)

/-- At the raw IR interface an injected function pointer can bypass the closed
module's target set. Portable invocation excludes such injected pointers. -/
theorem entry_provenance_matters :
    ∃ (ds : Decls) (name : String) (args : List Val),
      infer ds name = [] ∧ ¬ValidArgs (addressTaken ds) args ∧
        ¬Within [] (source (fun n => ds.lookup n) 2 name args) := by
  let ds : Decls := [
    ("apply", ⟨[0], .invoke (.place 0 []) .nil⟩),
    ("poll", ⟨[], .host .signalPending 0 .nil⟩)]
  refine ⟨ds, "apply", [.fnVal "poll"], ?_, ?_, ?_⟩
  · decide
  · intro supplied
    have forged := supplied (.fnVal "poll") (by simp)
    exact List.not_mem_nil (forged (List.mem_cons_self : "poll" ∈ ["poll"]))
  · intro bounded
    exact List.not_mem_nil (α := Effect) (a := .signalPending) bounded.1

end Risp.IORows
