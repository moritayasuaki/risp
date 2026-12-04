import IOPolyRows

/-! Soundness of callback row substitution for the interpreter and compiler.
The latent row of a value bounds the effect of calling any function pointer
stored in that value, including pointers inside pairs. -/
namespace Risp.IOPolyRows
open IOCompiler IOEffects IORows

/-- Every function pointer in a value can be invoked with any admissible
arguments and must stay within the supplied latent row at every recursion depth. -/
def LatentOK (ds : Decls) (row : Row) (v : Val) : Prop :=
  ∀ n ∈ valueTargets v, ∀ depth vs, ValidArgs (addressTaken ds) vs →
    Bounds row (ValidVal (addressTaken ds)) (source (fun k => ds.lookup k) depth n vs)

private theorem latent_mono {ds : Decls} {r s : Row} {v : Val}
    (h : LatentOK ds r v) (sub : r ⊆ s) : LatentOK ds s v :=
  fun n hn d vs ok => IORows.widen sub (fun _ hi => hi) _ (h n hn d vs ok)

private theorem project_post (p : Val → Prop) (v : Val) (path : List Nat)
    (descend : ∀ a b, p (.pair a b) → p a ∧ p b) (ok : p v) (row : Row) :
    Bounds row p (project v path) := by
  fun_induction project with
  | case1 => exact ok
  | case2 _ _ _ ih => exact ih (descend _ _ ok).1
  | case3 _ _ _ ih => exact ih (descend _ _ ok).2
  | case4 => trivial

/-- Both the closed set of addresses and the latent row are preserved as
values travel through call frames and pairs. -/
def ValOK (ds : Decls) (r : Row) (v : Val) : Prop :=
  ValidVal (addressTaken ds) v ∧ LatentOK ds r v

/-- Public instantiation premise for callback actuals, indexed in argument order. -/
def ArgsOK (ds : Decls) (ρ : Nat → Row) (vs : List Val) : Prop :=
  ∀ i v, vs[i]? = some v → ValOK ds (ρ i) v

theorem ArgsOK.valid {ds : Decls} {ρ : Nat → Row} {vs : List Val} (h : ArgsOK ds ρ vs) :
    ValidArgs (addressTaken ds) vs := by
  intro v hv
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp hv
  exact (h i v hi).1

private theorem ValOK.widen {ds : Decls} {r s : Row} {v : Val}
    (h : ValOK ds r v) (sub : r ⊆ s) : ValOK ds s v :=
  ⟨h.1, latent_mono h.2 sub⟩

private theorem ValOK.pair {ds : Decls} {r : Row} {x y : Val}
    (a : ValOK ds r x) (b : ValOK ds r y) : ValOK ds r (.pair x y) := by
  refine ⟨List.append_subset.mpr ⟨a.1, b.1⟩, ?_⟩
  intro n hn
  exact (List.mem_append.mp hn).elim (a.2 n) (b.2 n)

private theorem ValOK.closed {ds : Decls} {r : Row} {x y : Val}
    (a : ValOK ds r x) (b : ValOK ds r y) : ValOK ds r (.closed x y) := by
  refine ⟨List.append_subset.mpr ⟨a.1, b.1⟩, ?_⟩
  intro n hn
  exact (List.mem_append.mp hn).elim (a.2 n) (b.2 n)

private theorem ValOK.pack {ds : Decls} {r : Row} (fn : Val) (vs : List Val)
    (code : ValOK ds r fn) (saved : ∀ v ∈ vs, ValOK ds r v) :
    ValOK ds r (vs.foldl Val.closed fn) := by
  induction vs generalizing fn with
  | nil => exact code
  | cons v vs ih =>
    have parts := List.forall_mem_cons.mp saved
    exact ih (.closed fn v) (code.closed parts.1) parts.2

private theorem ValOK.children {ds : Decls} {r : Row} (x y : Val)
    (ok : ValOK ds r (.pair x y)) : ValOK ds r x ∧ ValOK ds r y := by
  have hv := List.append_subset.mp ok.1
  exact ⟨⟨hv.1, fun n hn => ok.2 n (List.mem_append_left _ hn)⟩,
         ⟨hv.2, fun n hn => ok.2 n (List.mem_append_right _ hn)⟩⟩

private theorem valOK_top {ds : Decls} {v : Val} (h : ValidVal (addressTaken ds) v) :
    ValOK ds allEffects v :=
  ⟨h, fun n _ d vs ok => IORows.widen (fun op _ => by cases op <;> simp [allEffects])
    (fun _ hi => hi) _ (sound_provenance ds d n vs ok)⟩

private theorem args_top {ds : Decls} {vs : List Val} (ok : ValidArgs (addressTaken ds) vs) :
    ArgsOK ds (fun _ => allEffects) vs :=
  fun i v hi => valOK_top (ok v (List.mem_iff_getElem?.mpr ⟨i,hi⟩))

theorem ArgsOK.portable {ds : Decls} {ρ : Nat → Row} {vs : List Val}
    (ok : ∀ v ∈ vs, valueTargets v = []) : ArgsOK ds ρ vs := by
  intro i v hv
  have empty := ok v (List.mem_iff_getElem?.mpr ⟨i,hv⟩)
  simp [ValOK, ValidVal, LatentOK, empty]

@[local simp] private theorem denote_append' (ρ : Nat → Row) (a b : Scheme) :
    denote ρ (a ++ b) = denote ρ a ++ denote ρ b := by simp [denote]
@[local simp] private theorem denote_concrete' (ρ : Nat → Row) (a : Row) :
    denote ρ (concrete a) = a := by
  induction a with
  | nil => rfl
  | cons op rest ih => simpa [denote, concrete] using congrArg (op :: ·) ih

private def applied (ρ : Nat → Row) (xs : List Scheme) (i : Nat) :=
  denote ρ (xs[i]?.getD [])

private theorem denote_subst' (ρ : Nat → Row) (xs : List Scheme) (r : Scheme) :
    denote ρ (subst xs r) = denote (applied ρ xs) r := by
  unfold denote subst
  rw [List.flatMap_assoc]
  congr 1
  funext a
  cases a <;> simp [applied, denote]

private def EnvOK (ds : Decls) (ρ : Nat → Row) (env : Env) (ae : AEnv) :=
  ∀ i v, env.lookup i = some v → ValOK ds (denote ρ ((ae.lookup i).getD [])) v

private theorem env_cons {ds : Decls} {ρ : Nat → Row} {e : Env} {a : AEnv}
    (ok : EnvOK ds ρ e a) (i : Nat) (v : Val) (r : Scheme) (hv : ValOK ds (denote ρ r) v) :
    EnvOK ds ρ ((i,v)::e) ((i,r)::a) := by
  intro k x hx
  by_cases eq : k = i
  · subst k
    simp_all
  · have hne : (k == i) = false := beq_eq_false_iff_ne.mpr eq
    simpa [List.lookup_cons, hne] using ok k x (by simpa [List.lookup_cons, hne] using hx)

private theorem formals_env (ds : Decls) (ρ : Nat → Row) (ps : List Nat)
    (vs : List Val) (args : ArgsOK ds ρ vs) : EnvOK ds ρ (ps.zip vs) (formals ps) := by
  have loop (ps : List Nat) (vs : List Val) (j : Nat)
      (ok : ArgsOK ds (fun i => ρ (j + i)) vs) :
      EnvOK ds ρ (ps.zip vs) ((ps.zipIdx j).map fun (k,i) => (k,[.param i])) := by
    induction ps generalizing vs j with
    | nil => simp [EnvOK]
    | cons k ks ih =>
      cases vs with
      | nil => simp [EnvOK]
      | cons v vs =>
        simp only [List.zipIdx_cons,List.map_cons,List.zip_cons_cons]
        apply env_cons
        · apply ih
          intro i x h
          simpa [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ok (i+1) x h
        · simpa [denote] using ok 0 v rfl
  exact loop ps vs 0 (by simpa using args)

private theorem args_cons {ds : Decls} (ρ : Nat → Row) {v vs x xs}
    (hv : ValOK ds (denote ρ x) v) (hvs : ArgsOK ds (applied ρ xs) vs) :
    ArgsOK ds (applied ρ (x::xs)) (v::vs) := by
  intro i w hw
  cases i with
  | zero => simp_all [applied]
  | succ i => exact hvs i w hw

/-- An upper bound for each named function when called with arbitrary
module-admissible arguments. Refinement can use any such table. -/
def BaseOK (ds : Decls) (base : Rows) : Prop :=
  ∀ n depth vs, ValidArgs (addressTaken ds) vs →
    Bounds (base n) (ValidVal (addressTaken ds)) (source (fun k => ds.lookup k) depth n vs)

private abbrev SoundAt (ds : Decls) (table : Table) (depth : Nat) :=
  ∀ name vs ρ, ArgsOK ds ρ vs →
    Bounds (denote ρ (table name).run) (ValOK ds (denote ρ (table name).latent))
      (source (fun k => ds.lookup k) depth name vs)

section
variable (ds : Decls) (base : Rows) (table : Table) (depth : Nat)
  (ρ : Nat → Row) (row : Row)
local notation "dispatch" => source (fun k => ds.lookup k) depth
local notation "allowed" => addressTaken ds

mutual
private theorem expr_bounds (baseOK : BaseOK ds base) (calls : SoundAt ds table depth) (env : Env) (ae : AEnv) (ok : EnvOK ds ρ env ae) (e : Expr)
    (refs : exprTargets e ⊆ allowed) (sub : denote ρ (analyze base table ae e).run ⊆ row) :
    Bounds row (ValOK ds (denote ρ (analyze base table ae e).latent)) (evalExpr dispatch env e) := by
  cases e with
  | lit v =>
    refine ⟨refs, ?_⟩
    intro n hn d vs ha
    apply IORows.widen _ (fun _ hi => hi) _ (baseOK n d vs ha)
    simp only [analyze, denote_concrete']
    exact fun _ he => List.mem_flatMap.mpr ⟨n,hn,he⟩
  | fnVal n kind =>
    refine ⟨refs, ?_⟩
    intro k hk d vs ha
    have : k = n := by simpa [valueTargets] using hk
    subst k
    simpa [analyze] using baseOK n d vs ha
  | close n _ as =>
    have parts := List.cons_subset.mp refs
    simp only [analyze, denote_append', denote_concrete'] at sub ⊢
    apply bounds_bind (args_bounds baseOK calls env ae ok as parts.2 sub)
    intro vs hvs
    apply ValOK.pack
    · apply ValOK.widen (r := base n) _ (List.subset_append_left ..)
      exact ⟨by simpa [ValidVal, valueTargets] using parts.1, fun name mem => by
        have eq : name = n := by simpa [valueTargets] using mem
        subst name
        exact baseOK n⟩
    · intro v member
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp member
      apply (hvs i v hi).widen
      apply List.Subset.trans _ (List.subset_append_right ..)
      apply denote_mono
      cases h : (analyzeArgs base table ae as).2[i]? with
      | none => simp
      | some r =>
        simp only [Option.getD_some]
        exact fun _ member => List.mem_flatten.mpr ⟨r,List.mem_of_getElem? h,member⟩
  | place i p =>
    simp only [evalExpr, IOCompiler.lookup, analyze]
    split
    next v found => exact project_post _ v p ValOK.children (ok i v found) row
    · trivial
  | pair a b =>
    simp only [analyze, denote_append', List.append_subset, exprTargets] at refs sub ⊢
    apply bounds_bind (expr_bounds baseOK calls env ae ok a refs.1 sub.1)
    intro x hx
    apply bounds_bind (expr_bounds baseOK calls env ae ok b refs.2 sub.2)
    intro y hy
    exact ValOK.pair (hx.widen (List.subset_append_left ..)) (hy.widen (List.subset_append_right ..))
  | branch c y n =>
    simp only [analyze, denote_append', List.append_subset, exprTargets] at refs sub ⊢
    apply bounds_bind (expr_bounds baseOK calls env ae ok c refs.1 sub.1)
    intro v _
    cases v with
    | boolean b => cases b
                   · exact IORows.widen (List.Subset.refl _) (fun _ h => h.widen (List.subset_append_right ..))
                       _ (expr_bounds baseOK calls env ae ok n refs.2.2 sub.2.2)
                   · exact IORows.widen (List.Subset.refl _) (fun _ h => h.widen (List.subset_append_left ..))
                       _ (expr_bounds baseOK calls env ae ok y refs.2.1 sub.2.1)
    | _ => trivial
  | block e => exact expr_bounds baseOK calls env ae ok e refs sub
  | bind i ty a b =>
    simp only [analyze, denote_append', List.append_subset, exprTargets] at refs sub ⊢
    apply bounds_bind (expr_bounds baseOK calls env ae ok a refs.1 sub.1)
    intro v hv
    exact expr_bounds baseOK calls _ _ (env_cons ok i v _ hv) b refs.2 sub.2
  | dropThen a b =>
    simp only [analyze, denote_append', List.append_subset, exprTargets] at refs sub ⊢
    apply bounds_bind (expr_bounds baseOK calls env ae ok a refs.1 sub.1)
    exact fun _ _ => expr_bounds baseOK calls env ae ok b refs.2 sub.2
  | scalar op as =>
    apply bounds_bind (args_bounds baseOK calls env ae ok as refs sub)
    intro vs _
    apply IORows.widen (List.Subset.refl _) _ _ (scalar_bounds row op vs [])
    intro v hv
    have empty := List.subset_nil.mp hv
    simp [ValOK, ValidVal, LatentOK, empty]
  | host op site as =>
    have hs : op ∈ row ∧ denote ρ (analyzeArgs base table ae as).1 ⊆ row := by
      simpa [analyze, denote, List.cons_subset] using sub
    apply bounds_bind (args_bounds baseOK calls env ae ok as refs hs.2)
    intro vs _
    apply IORows.widen (List.Subset.refl _) _ _ (prim_bounds row op hs.1 site vs [])
    intro v empty
    have targets : valueTargets v = [] := List.subset_nil.mp empty
    simp [ValOK, ValidVal, LatentOK, targets]
  | call n as =>
    simp only [analyze, callSummary, denote_append', denote_subst', List.append_subset] at sub ⊢
    apply bounds_bind (args_bounds baseOK calls env ae ok as refs sub.1)
    intro vs hvs
    exact IORows.widen sub.2 (fun _ hi => hi) _ (calls n vs _ hvs)
  | invoke f as =>
    cases known : functionItem f with
    | some n =>
      obtain ⟨ty,rfl⟩ := functionItem_some known
      simp only [analyze, functionItem, callSummary, denote_append', denote_subst',
                 List.append_subset, exprTargets] at refs sub ⊢
      apply bounds_bind (args_bounds baseOK calls env ae ok as refs.2 sub.1)
      intro vs hvs
      exact IORows.widen sub.2 (fun _ hi => hi) _ (calls n vs _ hvs)
    | none =>
      simp only [analyze, known, denote_append', denote_concrete', List.append_subset, exprTargets] at refs sub ⊢
      apply bounds_bind (expr_bounds baseOK calls env ae ok f refs.1 sub.1)
      intro v hv
      apply bounds_bind (args_bounds baseOK calls env ae ok as refs.2 sub.2.1)
      intro vs hvs
      apply IORows.widen sub.2.2 (fun _ => valOK_top)
      exact applyFn_bounds v vs hv.1 hvs.valid (fun n hn actuals valid => hv.2 n hn depth actuals valid)
private theorem args_bounds (baseOK : BaseOK ds base) (calls : SoundAt ds table depth) (env : Env) (ae : AEnv) (ok : EnvOK ds ρ env ae) (as : Args)
    (refs : argTargets as ⊆ allowed) (sub : denote ρ (analyzeArgs base table ae as).1 ⊆ row) :
    Bounds row (ArgsOK ds (applied ρ (analyzeArgs base table ae as).2)) (evalArgs dispatch env as) := by
  cases as with
  | nil => intro i v h; simp at h
  | cons a as =>
    simp only [analyzeArgs, denote_append', List.append_subset, argTargets] at refs sub ⊢
    apply bounds_bind (expr_bounds baseOK calls env ae ok a refs.1 sub.1)
    intro v hv
    apply bounds_bind (args_bounds baseOK calls env ae ok as refs.2 sub.2)
    exact fun vs hvs => args_cons ρ hv hvs
end
end

/-- Any table closed under the symbolic transfer is sound after every admissible
row substitution. The result's latent row also bounds every callback it contains. -/
theorem closed_sound (ds : Decls) (base : Rows) (baseOK : BaseOK ds base) (table : Table)
    (closed : Closed ds base table)
    (depth : Nat)
    (name : String) (args : List Val) (ρ : Nat → Row) (ok : ArgsOK ds ρ args) :
    Bounds (denote ρ (table name).run) (ValOK ds (denote ρ (table name).latent))
      (source (fun n => ds.lookup n) depth name args) := by
  induction depth generalizing name args ρ with
  | zero => trivial
  | succ d ih =>
    simp only [source]
    split
    · trivial
    next f found =>
      split
      · obtain ⟨runSub, latSub⟩ := closed name f found
        apply IORows.widen (List.Subset.refl _) (fun _ hv => ValOK.widen hv (denote_mono ρ latSub))
        exact expr_bounds ds base table d ρ _ baseOK ih _ _ (formals_env ds ρ f.params args ok)
          f.body (program_targets ds name f found) (denote_mono ρ runSub)
      · trivial

private theorem bounds_meet {a b c : Row} {p : α → Prop} (t : Tree α)
    (keep : ∀ op ∈ a, op ∈ b → op ∈ c) (left : Bounds a p t) (right : Bounds b p t) :
    Bounds c p t := by
  induction t with
  | done => exact left
  | cutoff | failed => trivial
  | ask q k _ ih => exact ⟨keep q.effect left.1 right.1, fun r => ih r (left.2 r) (right.2 r)⟩

/-- Narrowing a named pointer's latent effects is sound at every iteration:
the previous bound and the instantiated scheme hold on the very same tree. -/
theorem namedBase_sound (ds : Decls) : BaseOK ds (namedBase ds) := by
  apply namedBase_preserves ds (BaseOK ds) (fun n d => sound_provenance ds d n)
  intro base hb n depth vs ok
  apply bounds_meet _ (fun _ a b => mem_stepBase.mpr ⟨a,b⟩) (hb n depth vs ok)
  exact IORows.widen (List.Subset.refl _) (fun _ hv => hv.1) _
    (closed_sound ds base hb (solve ds base) (solve_closed ds base) depth n vs _ (args_top ok))

/-- Concrete substitution obtained from the refined unconditional rows of the actual function
pointers. Portable values have no latent effects. -/
def actualRows (ds : Decls) (vs : List Val) (i : Nat) : Row :=
  ((vs[i]?).toList.flatMap valueTargets).flatMap (namedBase ds)

theorem actualRows_valid {ds : Decls} {vs : List Val} (ok : ValidArgs (addressTaken ds) vs) :
    ArgsOK ds (actualRows ds vs) vs := by
  intro i v hv
  refine ⟨ok v (List.mem_iff_getElem?.mpr ⟨i,hv⟩), ?_⟩
  intro n hn d args argsOk
  apply IORows.widen _ (fun _ hi => hi) _ (namedBase_sound ds n d args argsOk)
  intro op hop
  simp [actualRows, hv]
  exact ⟨n, hn, hop⟩

/-- The inferred scheme bounds every source request under any semantic row
assignment satisfying the actual arguments. -/
theorem sound (ds : Decls) (depth : Nat) (name : String) (args : List Val)
    (ρ : Nat → Row) (ok : ArgsOK ds ρ args) :
    Bounds (denote ρ (infer ds name).run) (ValOK ds (denote ρ (infer ds name).latent))
      (source (fun n => ds.lookup n) depth name args) :=
  closed_sound ds (namedBase ds) (namedBase_sound ds) (infer ds) (infer_closed ds) depth name args ρ ok

open IOCompiler.Observation

theorem observed_cek (ds : Decls) (depth : Nat) (name : String) (args : List Val)
    (ρ : Nat → Row) (ok : ArgsOK ds ρ args) (h : Handler σ) (s : σ) :
    ∀ e ∈ (observe h (IOCEK.invoke (fun n => ds.lookup n) depth name args) s).events,
      e.request.effect ∈ denote ρ (infer ds name).run := by
  rw [IOCEK.invoke_eq_source]
  exact events_within h _ s
    (IORows.widen (List.Subset.refl _) (fun _ _ => True.intro) _ (sound ds depth name args ρ ok))

theorem observed_native (ds : Decls) (depth : Nat) (name : String) (args : List Val)
    (ρ : Nat → Row) (ok : ArgsOK ds ρ args) (h : Handler σ) (s : σ) :
    ∀ e ∈ (observe h (native (compileProgram (fun n => ds.lookup n)) depth name args) s).events,
      e.request.effect ∈ denote ρ (infer ds name).run := by
  simpa only [native_eq_source, IOCEK.invoke_eq_source] using observed_cek ds depth name args ρ ok h s

/-- One concrete instantiation bounds both engines and they produce the same
ordered transcript, outcome and final host state, including on host failure. -/
theorem concrete_observation (ds : Decls) (depth : Nat) (name : String) (args : List Val)
    (ok : ValidArgs (addressTaken ds) args) (h : Handler σ) (s : σ) :
    let p := fun n => ds.lookup n
    let compiled := observe h (native (compileProgram p) depth name args) s
    let interpreted := observe h (IOCEK.invoke p depth name args) s
    compiled = interpreted ∧ ∀ e ∈ compiled.events,
      e.request.effect ∈ denote (actualRows ds args) (infer ds name).run :=
  ⟨by simp only [native_eq_source, IOCEK.invoke_eq_source],
    observed_native ds depth name args _ (actualRows_valid ok) h s⟩

/-- Finite traces of a diverging invocation satisfy the same instantiated row. -/
theorem prefix_sound (ds : Decls) (name : String) (args : List Val)
    (ρ : Nat → Row) (ok : ArgsOK ds ρ args) (h : Handler σ) (s : σ) (events : List Event) :
    let p := fun n => ds.lookup n
    let machine := fun n => IOCEK.invoke p n name args
    let target := fun n => native (compileProgram p) n name args
    (HasPrefix machine h s events ↔ HasPrefix target h s events) ∧
    (HasPrefix machine h s events → ∀ e ∈ events, e.request.effect ∈ denote ρ (infer ds name).run) := by
  refine ⟨by simp only [native_eq_source, IOCEK.invoke_eq_source], ?_⟩
  rintro ⟨n, tail, he⟩ e mem
  apply observed_cek ds n name args ρ ok h s e
  rw [← he]
  exact List.mem_append_left _ mem

end Risp.IOPolyRows
