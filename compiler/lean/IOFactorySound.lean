import IOFactoryRows

/-! A row at stage k describes only the requests in that invocation. A
successful return carries the contract for the remaining stages. -/
namespace Risp.IOFactoryRows
open IOCompiler IOEffects IORows

abbrev StageRows := Nat → Row

/-- Callable fields of a returned value. An active closure carries its complete
environment. Function values saved inside that environment are private. -/
def callbacks : Val → List Val
  | .pair a b => callbacks a ++ callbacks b
  | .fnVal n => [.fnVal n]
  | .closed f v => [.closed f v]
  | _ => []

private theorem callback_targets {v f : Val} (found : f ∈ callbacks v) :
    valueTargets f ⊆ valueTargets v := by
  induction v with
  | pair a b ia ib =>
    obtain left | right := List.mem_append.mp found
    · exact (ia left).trans (List.subset_append_left ..)
    · exact (ib right).trans (List.subset_append_right ..)
  | closed | fnVal =>
    simp [callbacks] at found
    subst f
    exact List.Subset.refl _
  | _ => simp [callbacks] at found

private theorem callbacks_pack (n : String) (vs : List Val) :
    callbacks (packClosure n vs) = [packClosure n vs] := by
  have aux (xs : List Val) (f : Val) (h : callbacks f = [f]) :
      callbacks (xs.foldl Val.closed f) = [xs.foldl Val.closed f] := by
    induction xs generalizing f with
    | nil => exact h
    | cons _ _ ih => exact ih _ rfl
  exact aux vs _ rfl

/-- Invoking a packed closure passes this instance’s saved values before the new operands. -/
theorem apply_pack (d : Dispatch) (n : String) (saved vs : List Val) :
    applyFn d (packClosure n saved) vs = d n (saved ++ vs) := by
  have aux (xs : List Val) (f : Val) (args : List Val) :
      applyFn d (xs.foldl Val.closed f) args = applyFn d f (xs ++ args) := by
    induction xs generalizing f args with
    | nil => rfl
    | cons _ _ ih => exact ih _ args
  exact aux saved _ vs

/-- Check any finite number of successive invocations, with an independent
call-depth budget and any module-admissible arguments at each invocation. -/
def ValueAt (ds : Decls) : Nat → StageRows → Val → Prop
  | 0, _, v => ValidVal (addressTaken ds) v
  | k+1, rows, v => ∀ f ∈ callbacks v, ∀ depth args, ValidArgs (addressTaken ds) args →
    Bounds (rows 0) (ValueAt ds k (fun j => rows (j+1)))
      (applyFn (source (fun name => ds.lookup name) depth) f args)

def ValOK (ds : Decls) (rows : StageRows) (v : Val) := ∀ k, ValueAt ds k rows v

def ArgsOK (ds : Decls) (ρ : Nat → StageRows) (vs : List Val) :=
  ∀ i v, vs[i]? = some v → ValOK ds (ρ i) v

theorem ArgsOK.valid {ds : Decls} {ρ : Nat → StageRows} {vs : List Val} (ok : ArgsOK ds ρ vs) :
    ValidArgs (addressTaken ds) vs := by
  intro v hv
  obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hv
  exact ok i v hi 0

private theorem allEffects_mem (e : Effect) : e ∈ allEffects := by cases e <;> simp [allEffects]

private theorem ValOK.empty {ds : Decls} {v : Val} {r : StageRows} (empty : valueTargets v = []) :
    ValOK ds r v := by
  intro k
  cases k with
  | zero => simp [ValueAt, ValidVal, empty]
  | succ k =>
    intro f hf d vs valid
    have no := (callback_targets hf).trans (List.subset_nil.mpr empty)
    apply applyFn_bounds f vs (no.trans (List.nil_subset _)) valid
    exact fun _ hn => False.elim (List.not_mem_nil (no hn))

theorem ArgsOK.portable {ds : Decls} {ρ : Nat → StageRows} {vs : List Val}
    (ok : ∀ v ∈ vs, valueTargets v = []) : ArgsOK ds ρ vs :=
  fun i v found => ValOK.empty (ok v (List.mem_iff_getElem?.mpr ⟨i,found⟩))

private theorem ValOK.widen {ds : Decls} {r s : StageRows} {v : Val}
    (ok : ValOK ds r v) (sub : ∀ k, r k ⊆ s k) : ValOK ds s v := by
  have transfer (k : Nat) (r s : StageRows) (sub : ∀ i, r i ⊆ s i) (v : Val)
      (h : ValueAt ds k r v) : ValueAt ds k s v := by
    induction k generalizing r s v with
    | zero => exact h
    | succ k ih =>
      intro n hn d vs hv
      exact IORows.widen (sub 0) (ih _ _ (fun i => sub (i+1))) _ (h n hn d vs hv)
  exact fun k => transfer k r s sub v (ok k)

private theorem ValOK.of_targets {ds : Decls} {r : StageRows} {x y : Val} (hy : ValOK ds r y)
    (orig : valueTargets x ⊆ valueTargets y) (sub : callbacks x ⊆ callbacks y) : ValOK ds r x := by
  intro k
  cases k with
  | zero => exact orig.trans (hy 0)
  | succ k => exact fun n hn => hy (k+1) n (sub hn)

private theorem ValOK.pair {ds : Decls} {r : StageRows} {x y : Val}
    (a : ValOK ds r x) (b : ValOK ds r y) : ValOK ds r (.pair x y) := by
  intro k
  cases k with
  | zero => exact List.append_subset.mpr ⟨a 0, b 0⟩
  | succ k =>
    intro n hn
    exact (List.mem_append.mp hn).elim (a (k+1) n) (b (k+1) n)

private theorem ValOK.children {ds : Decls} {r : StageRows} (x y : Val)
    (h : ValOK ds r (.pair x y)) : ValOK ds r x ∧ ValOK ds r y :=
  ⟨h.of_targets (List.subset_append_left ..) (List.subset_append_left ..),
   h.of_targets (List.subset_append_right ..) (List.subset_append_right ..)⟩

private theorem bounds_forall (t : Tree α) (f : Nat → α → Prop) (r : Row)
    (h : ∀ k, Bounds r (f k) t) : Bounds r (fun x => ∀ k, f k x) t := by
  induction t with
  | done v => exact fun k => h k
  | cutoff | failed => trivial
  | ask q cont site ih =>
    exact ⟨(h 0).1, fun ans => ih ans fun k => (h k).2 ans⟩

/-- The row bound for this invocation and its returned callback contract come
from the same execution. This applies at every stage of a return chain. -/
theorem ValOK.call {ds : Decls} {v : Val} {r : StageRows} (ok : ValOK ds r v)
    (f : Val) (target : f ∈ callbacks v) (depth : Nat) (args : List Val)
    (valid : ValidArgs (addressTaken ds) args) :
    Bounds (r 0) (ValOK ds (fun j => r (j+1)))
      (applyFn (source (fun name => ds.lookup name) depth) f args) :=
  bounds_forall _ _ _ (fun k => ok (k+1) f target depth args valid)

private theorem ValOK.of_calls {ds : Decls} {v : Val} {r : StageRows}
    (valid : ValidVal (addressTaken ds) v)
    (calls : ∀ f ∈ callbacks v, ∀ depth args, ValidArgs (addressTaken ds) args →
      Bounds (r 0) (ValOK ds (fun i => r (i+1))) (applyFn (source (fun key => ds.lookup key) depth) f args)) :
    ValOK ds r v := by
  intro k
  cases k with
  | zero => exact valid
  | succ k =>
    intro n hn d vs hv
    exact IORows.widen (List.Subset.refl _) (fun _ h => h k) _ (calls n hn d vs hv)

private theorem ValOK.top {ds : Decls} {v : Val} (vok : ValidVal (addressTaken ds) v) :
    ValOK ds (fun _ => allEffects) v := by
  intro k
  induction k generalizing v with
  | zero => exact vok
  | succ k ih =>
    intro f hf d vs hv
    apply applyFn_bounds f vs ((callback_targets hf).trans vok) hv
    intro n _ vs hv
    exact IORows.widen (fun e _ => allEffects_mem e) (fun _ hv => ih hv) _ (sound_provenance ds d n vs hv)

private theorem args_top {ds : Decls} {vs : List Val} (ok : ValidArgs (addressTaken ds) vs) :
    ArgsOK ds (fun _ _ => allEffects) vs :=
  fun i v hi => ValOK.top (ok v (List.mem_iff_getElem?.mpr ⟨i,hi⟩))

private theorem project_post (p : Val → Prop) (v : Val) (path : List Nat)
    (descend : ∀ a b, p (.pair a b) → p a ∧ p b) (ok : p v) (row : Row) :
    Bounds row p (project v path) := by
  fun_induction project with
  | case1 => exact ok
  | case2 _ _ _ ih => exact ih (descend _ _ ok).1
  | case3 _ _ _ ih => exact ih (descend _ _ ok).2
  | case4 => trivial

private theorem bounds_meet {a b c : Row} {p q r : α → Prop} (t : Tree α)
    (sub : ∀ op ∈ a, op ∈ b → op ∈ c) (post : ∀ v, p v → q v → r v)
    (left : Bounds a p t) (right : Bounds b q t) : Bounds c r t := by
  induction t with
  | done v => exact post v left right
  | cutoff | failed => trivial
  | ask req next site ih =>
    exact ⟨sub _ left.1 right.1, fun ans => ih ans (left.2 ans) (right.2 ans)⟩

private theorem ValOK.meet {ds : Decls} {r s t : StageRows} {v : Val}
    (sub : ∀ k e, e ∈ r k → e ∈ s k → e ∈ t k) (left : ValOK ds r v) (right : ValOK ds s v) :
    ValOK ds t v := by
  have aux (k : Nat) (r s t : StageRows) (v : Val)
      (sub : ∀ j e, e ∈ r j → e ∈ s j → e ∈ t j)
      (hr : ValueAt ds k r v) (hs : ValueAt ds k s v) : ValueAt ds k t v := by
    induction k generalizing r s t v with
    | zero => exact hr
    | succ k ih =>
      intro n hn d vs valid
      exact bounds_meet _ (sub 0) (fun x => ih _ _ _ x (fun j => sub (j+1)))
        (hr n hn d vs valid) (hs n hn d vs valid)
  exact fun k => aux k r s t v sub (left k) (right k)

open IOCompiler.Observation

private theorem observed_post {r : Row} {p : α → Prop} (h : Handler σ) (t : Tree α) (s : σ)
    (ok : Bounds r p t) (v : α) (returned : (observe h t s).result = some (.ok v)) : p v := by
  induction t generalizing s with
  | done x =>
    have same : x = v := by simpa [observe] using returned
    exact same ▸ ok
  | cutoff | failed => simp [observe] at returned
  | ask req next site ih =>
    cases step : h req s with
    | mk ans s' =>
      cases ans with
      | error reason => simp [observe, step] at returned
      | ok ans => exact ih ans s' (ok.2 ans) (by simpa [observe, step] using returned)

/-- The engines produce identical ordered reports. This phase's requests fit
its own row; on success the returned value supports every subsequent phase. -/
def StageReport (ds : Decls) (rows : StageRows) (depth : Nat) (name : String)
    (args : List Val) (h : Handler σ) (s : σ) : Prop :=
  let p := fun n => ds.lookup n
  let interpreted := observe h (IOCEK.invoke p depth name args) s
  let compiled := observe h (native (compileProgram p) depth name args) s
  compiled = interpreted ∧ (∀ e ∈ interpreted.events, e.request.effect ∈ rows 0) ∧
    ∀ v, interpreted.result = some (.ok v) → ValOK ds (fun k => rows (k+1)) v

private theorem stageReport_of_bounds {ds : Decls} {rows : StageRows} {depth : Nat}
    {name : String} {vs : List Val} (h : Handler σ) (s : σ)
    (bound : Bounds (rows 0) (ValOK ds (fun k => rows (k+1)))
      (source (fun n => ds.lookup n) depth name vs)) : StageReport ds rows depth name vs h s := by
  simp only [StageReport, native_eq_source, IOCEK.invoke_eq_source, true_and]
  exact ⟨events_within h _ s (IORows.widen (List.Subset.refl _) (fun _ _ => True.intro) _ bound),
    observed_post h _ s bound⟩

/-- A subsequent invocation uses the returned code and saved operands. -/
def CallbackReport (ds : Decls) (rows : StageRows) (depth : Nat) (f : Val)
    (args : List Val) (h : Handler σ) (s : σ) : Prop :=
  let p := fun n => ds.lookup n
  let interpreted := observe h (applyFn (IOCEK.invoke p depth) f args) s
  let compiled := observe h (applyFn (native (compileProgram p) depth) f args) s
  compiled = interpreted ∧ (∀ e ∈ interpreted.events, e.request.effect ∈ rows 0) ∧
    ∀ v, interpreted.result = some (.ok v) → ValOK ds (fun k => rows (k+1)) v

theorem ValOK.observe {ds : Decls} {rows : StageRows} {v : Val} (ok : ValOK ds rows v)
    (f : Val) (found : f ∈ callbacks v) (depth : Nat) (args : List Val)
    (valid : ValidArgs (addressTaken ds) args) (h : Handler σ) (s : σ) :
    CallbackReport ds rows depth f args h s := by
  simp only [CallbackReport, native_eq_source, IOCEK.invoke_eq_source, true_and]
  have bound := ok.call f found depth args valid
  exact ⟨events_within h _ s (IORows.widen (List.Subset.refl _) (fun _ _ => True.intro) _ bound),
    observed_post h _ s bound⟩

theorem StageReport.weaken {ds : Decls} {r t : StageRows} {depth name args}
    {h : Handler σ} {s : σ} (ok : StageReport ds r depth name args h s) (sub : ∀ k, r k ⊆ t k) :
    StageReport ds t depth name args h s :=
  ⟨ok.1, fun e he => sub 0 (ok.2.1 e he), fun x hx =>
    (ok.2.2 x hx).widen (fun i => sub (i+1))⟩

/-- Continue from the factory's final host state. A failed or nonreturning
factory never supplies the successful value required for the second call. -/
theorem StageReport.returned_call {ds : Decls} {r : StageRows} {depth name args}
    {h : Handler σ} {s : σ} (first : StageReport ds r depth name args h s) (v : Val)
    (returned : (observe h (IOCEK.invoke (fun n => ds.lookup n) depth name args) s).result = some (.ok v))
    (target : Val) (found : target ∈ callbacks v) (nextDepth : Nat) (vs : List Val)
    (valid : ValidArgs (addressTaken ds) vs) :
    CallbackReport ds (fun k => r (k+1)) nextDepth target vs h
      (observe h (IOCEK.invoke (fun n => ds.lookup n) depth name args) s).state :=
  (first.2.2 v returned).observe target found nextDepth vs valid h _


/-- The same contract composes again when a capturing closure returns another
closure. Each invocation continues with the previous host state. -/
theorem CallbackReport.returned_call {ds : Decls} {r : StageRows} {depth fn args}
    {h : Handler σ} {s : σ} (first : CallbackReport ds r depth fn args h s) (v target : Val)
    (returned : (observe h (applyFn (IOCEK.invoke (fun n => ds.lookup n) depth) fn args) s).result = some (.ok v))
    (found : target ∈ callbacks v) (nextDepth : Nat) (vs : List Val)
    (valid : ValidArgs (addressTaken ds) vs) :
    CallbackReport ds (fun k => r (k+1)) nextDepth target vs h
      (observe h (applyFn (IOCEK.invoke (fun n => ds.lookup n) depth) fn args) s).state :=
  (first.2.2 v returned).observe target found nextDepth vs valid h _

@[local simp] private theorem denote_append (ρ : Nat → StageRows) (a b : Scheme) :
    denote ρ (a ++ b) = denote ρ a ++ denote ρ b := by simp [denote]

@[local simp] private theorem denote_concrete (ρ : Nat → StageRows) (a : Row) :
    denote ρ (concrete a) = a := by
  induction a with
  | nil => rfl
  | cons op rest ih => simpa [denote, concrete] using congrArg (op :: ·) ih

private def applied (ρ : Nat → StageRows) (xs : List Summary) (i k : Nat) :=
  denote ρ (((xs[i]?).map (· k)).getD [])

@[local simp] private theorem denote_subst (ρ : Nat → StageRows) (xs : List Summary) (r : Scheme) :
    denote ρ (subst xs r) = denote (applied ρ xs) r := by
  unfold denote subst
  rw [List.flatMap_assoc]
  congr 1
  funext a
  cases a <;> simp [applied, denote]

private def EnvOK (ds : Decls) (ρ : Nat → StageRows) (env : Env) (ae : AEnv) :=
  ∀ i v, env.lookup i = some v →
    ValOK ds (fun k => denote ρ (((ae.lookup i).getD (fun _ => [])) k)) v

private theorem env_cons {ds : Decls} {ρ : Nat → StageRows} {e : Env} {a : AEnv}
    (ok : EnvOK ds ρ e a) (i : Nat) (v : Val) (r : Summary) (hv : ValOK ds (fun k => denote ρ (r k)) v) :
    EnvOK ds ρ ((i,v)::e) ((i,r)::a) := by
  intro k x hx
  by_cases eq : k = i
  · subst k; simp_all
  · have hne : (k == i) = false := beq_eq_false_iff_ne.mpr eq
    simpa [List.lookup_cons, hne] using ok k x (by simpa [List.lookup_cons, hne] using hx)

private theorem formals_env (cap : Nat) (ds : Decls) (ρ : Nat → StageRows) (ps : List Nat)
    (vs : List Val) (args : ArgsOK ds ρ vs) : EnvOK ds ρ (ps.zip vs) (formals cap ps) := by
  have loop (ps : List Nat) (vs : List Val) (j : Nat)
      (ok : ArgsOK ds (fun i => ρ (j+i)) vs) :
      EnvOK ds ρ (ps.zip vs) ((ps.zipIdx j).map fun (id,i) =>
        (id,fun k => if k < cap then [.param i k] else concrete allEffects)) := by
    induction ps generalizing vs j with
    | nil => simp [EnvOK]
    | cons id ids ih =>
      cases vs with
      | nil => simp [EnvOK]
      | cons x xs =>
        simp only [List.zipIdx_cons,List.map_cons,List.zip_cons_cons]
        apply env_cons
        · apply ih
          intro i v hi
          simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ok (i+1) v hi
        · apply (ok 0 x rfl).widen
          intro k e he
          by_cases h : k < cap
          · simpa [h, denote] using he
          · simp [h]
  exact loop ps vs 0 (by simpa using args)

private theorem args_cons {ds : Decls} (ρ : Nat → StageRows) {v vs x xs}
    (hv : ValOK ds (fun k => denote ρ (x k)) v) (hvs : ArgsOK ds (applied ρ xs) vs) :
    ArgsOK ds (applied ρ (x::xs)) (v::vs) := by
  intro i w hw
  cases i with
  | zero =>
    have eq : v = w := by simpa using hw
    subst w
    exact hv
  | succ i => exact hvs i w hw

private def captureAssignment (ρ : Nat → StageRows) (xs : List Summary) (i k : Nat) :=
  ((xs[i]?).map (fun f => denote ρ (f k))).getD allEffects

private theorem capture_denote (ρ : Nat → StageRows) (xs : List Summary) (r : Scheme) :
    denote ρ (captureSubst xs r) = denote (captureAssignment ρ xs) r := by
  unfold denote captureSubst
  rw [List.flatMap_assoc]
  congr 1
  funext a
  cases a with
  | op => rfl
  | param i k =>
    cases hx : xs[i]? with
    | none => simpa [hx, captureAssignment, denote] using denote_concrete ρ allEffects
    | some val => simp [hx, captureAssignment, denote]

private theorem append_capture_args {ds : Decls} (ρ : Nat → StageRows) (xs : List Summary) (saved vs : List Val)
    (same : saved.length = xs.length)
    (ok : ArgsOK ds (applied ρ xs) saved) (valid : ValidArgs (addressTaken ds) vs) :
    ArgsOK ds (captureAssignment ρ xs) (saved ++ vs) := by
  intro i v hv
  by_cases hi : i < saved.length
  · rw [List.getElem?_append_left hi] at hv
    have ix : i < xs.length := same ▸ hi
    have eq : captureAssignment ρ xs i = applied ρ xs i := by
      funext k
      simp [captureAssignment, applied, List.getElem?_eq_getElem ix]
    rw [eq]
    exact ok i v hv
  · have ix : xs[i]? = none := List.getElem?_eq_none (by omega)
    have eq : captureAssignment ρ xs i = fun _ => allEffects := by
      funext k
      simp [captureAssignment, ix]
    rw [eq]
    apply ValOK.top
    apply valid
    rw [List.getElem?_append_right (Nat.le_of_not_gt hi)] at hv
    exact List.mem_iff_getElem?.mpr ⟨_,hv⟩

/-- An unconditional profile has to work with all module-admissible inputs
at every stage, including callbacks returned by a named function. -/
def BaseOK (ds : Decls) (base : Base) : Prop :=
  ∀ n depth vs, ValidArgs (addressTaken ds) vs →
    Bounds (base n 0) (ValOK ds (fun k => base n (k+1))) (source (fun key => ds.lookup key) depth n vs)

private abbrev SoundAt (ds : Decls) (table : Table) (depth : Nat) :=
  ∀ name vs ρ, ArgsOK ds ρ vs →
    Bounds (denote ρ (table name 0)) (ValOK ds (fun k => denote ρ (table name (k+1))))
      (source (fun n => ds.lookup n) depth name vs)

section
variable (ds : Decls) (base : Base) (templates table : Table) (depth : Nat) (ρ : Nat → StageRows) (row : Row)
local notation "dispatch" => source (fun k => ds.lookup k) depth
local notation "allowed" => addressTaken ds

mutual
private theorem expr_bounds (baseOK : BaseOK ds base) (prior : ∀ d, SoundAt ds templates d) (calls : SoundAt ds table depth)
    (env : Env) (ae : AEnv) (ok : EnvOK ds ρ env ae) (e : Expr)
    (refs : exprTargets e ⊆ allowed) (sub : denote ρ (analyze base templates table ae e 0) ⊆ row) :
    Bounds row (ValOK ds (fun k => denote ρ (analyze base templates table ae e (k+1))))
      (evalExpr dispatch env e) := by
  cases e with
  | lit v =>
    apply ValOK.of_calls refs
    intro f hf d vs ha
    apply applyFn_bounds f vs ((callback_targets hf).trans refs) ha
    intro n hn args valid
    have incl (k : Nat) : base n k ⊆ (valueTargets v).flatMap (fun name => base name k) :=
      fun _ he => List.mem_flatMap.mpr ⟨n,callback_targets hf hn,he⟩
    simp only [analyze,mkSummary,denote_concrete]
    exact IORows.widen (incl 0) (fun _ hv => hv.widen (fun i => incl (i+1))) _ (baseOK n d args valid)
  | fnVal n kind =>
    apply ValOK.of_calls (v := .fnVal n) refs
    intro f hf d vs ha
    have : f = .fnVal n := by simpa [callbacks] using hf
    subst f
    simpa [analyze,mkSummary,applyFn] using baseOK n d vs ha
  | close n ty caps =>
    have refs' := List.cons_subset.mp refs
    apply bounds_bind (args_bounds baseOK prior calls env ae ok caps refs'.2 sub)
    intro saved hs
    obtain ⟨hs, same⟩ := hs
    apply ValOK.of_calls (valid_closure_environment _ _ (by simpa [ValidVal,valueTargets] using refs'.1) hs.valid)
    intro f hf d vs hv
    change f ∈ callbacks (packClosure n saved) at hf
    have eq : f = packClosure n saved := by simpa [callbacks_pack] using hf
    subst f
    simp only [apply_pack, analyze, mkSummary, capture_denote]
    exact prior d n (saved ++ vs) _ (append_capture_args ρ _ _ _ same hs hv)
  | place i p =>
    simp only [evalExpr, IOCompiler.lookup, analyze, mkSummary]
    split
    next v found => exact project_post _ v p ValOK.children (ok i v found) row
    · trivial
  | pair a b =>
    simp only [analyze, denote_append, List.append_subset, exprTargets] at refs sub ⊢
    apply bounds_bind (expr_bounds baseOK prior calls env ae ok a refs.1 sub.1)
    intro x hx
    apply bounds_bind (expr_bounds baseOK prior calls env ae ok b refs.2 sub.2)
    intro y hy
    exact ValOK.pair (hx.widen (fun _ => List.subset_append_left ..))
      (hy.widen (fun _ => List.subset_append_right ..))
  | branch c y n =>
    simp only [analyze, mkSummary, denote_append, List.append_subset, exprTargets] at refs sub ⊢
    apply bounds_bind (expr_bounds baseOK prior calls env ae ok c refs.1 sub.1)
    intro v _
    cases v with
    | boolean b =>
      cases b
      · exact IORows.widen (List.Subset.refl _) (fun _ h => h.widen (fun _ => List.subset_append_right ..))
          _ (expr_bounds baseOK prior calls env ae ok n refs.2.2 sub.2.2)
      · exact IORows.widen (List.Subset.refl _) (fun _ h => h.widen (fun _ => List.subset_append_left ..))
          _ (expr_bounds baseOK prior calls env ae ok y refs.2.1 sub.2.1)
    | _ => trivial
  | block e => exact expr_bounds baseOK prior calls env ae ok e refs sub
  | bind i ty a b =>
    simp only [analyze, mkSummary, denote_append, List.append_subset, exprTargets] at refs sub ⊢
    apply bounds_bind (expr_bounds baseOK prior calls env ae ok a refs.1 sub.1)
    intro v hv
    exact expr_bounds baseOK prior calls _ _ (env_cons ok i v _ hv) b refs.2 sub.2
  | dropThen a b =>
    simp only [analyze, mkSummary, denote_append, List.append_subset, exprTargets] at refs sub ⊢
    apply bounds_bind (expr_bounds baseOK prior calls env ae ok a refs.1 sub.1)
    exact fun _ _ => expr_bounds baseOK prior calls env ae ok b refs.2 sub.2
  | scalar op as =>
    apply bounds_bind (args_bounds baseOK prior calls env ae ok as refs sub)
    intro vs _
    exact IORows.widen (List.Subset.refl _) (fun _ h => ValOK.empty (List.subset_nil.mp h)) _ (scalar_bounds row op vs [])
  | host op site as =>
    have hs : op ∈ row ∧ denote ρ (analyzeArgs base templates table ae as).1 ⊆ row := by
      simpa [analyze, mkSummary, denote, List.cons_subset] using sub
    apply bounds_bind (args_bounds baseOK prior calls env ae ok as refs hs.2)
    intro vs _
    apply IORows.widen (List.Subset.refl _) _ _ (prim_bounds row op hs.1 site vs [])
    exact fun _ noTargets => ValOK.empty (List.subset_nil.mp noTargets)
  | call n as =>
    simp only [analyze, mkSummary, callSummary, denote_append, denote_subst, List.append_subset] at sub ⊢
    apply bounds_bind (args_bounds baseOK prior calls env ae ok as refs sub.1)
    intro vs hvs
    exact IORows.widen sub.2 (fun _ hi => hi) _ (calls n vs _ hvs.1)
  | invoke f as =>
    cases known : IOPolyRows.functionItem f with
    | some n =>
      obtain ⟨ty,rfl⟩ := IOPolyRows.functionItem_some known
      simp only [analyze, IOPolyRows.functionItem, callSummary, mkSummary, denote_append, denote_subst,
                 List.append_subset, exprTargets] at refs sub ⊢
      apply bounds_bind (args_bounds baseOK prior calls env ae ok as refs.2 sub.1)
      intro vs hvs
      exact IORows.widen sub.2 (fun _ hi => hi) _ (calls n vs _ hvs.1)
    | none =>
      simp only [analyze, known, mkSummary, denote_append, List.append_subset, exprTargets] at refs sub ⊢
      apply bounds_bind (expr_bounds baseOK prior calls env ae ok f refs.1 sub.1)
      intro v hv
      apply bounds_bind (args_bounds baseOK prior calls env ae ok as refs.2 sub.2.1)
      intro vs hvs
      cases v with
      | fnVal | closed =>
        exact IORows.widen sub.2.2 (fun _ hi => hi) _ (hv.call _ (by simp [callbacks]) depth vs hvs.1.valid)
      | _ => trivial
private theorem args_bounds (baseOK : BaseOK ds base) (prior : ∀ d, SoundAt ds templates d) (calls : SoundAt ds table depth)
    (env : Env) (ae : AEnv) (ok : EnvOK ds ρ env ae) (as : Args)
    (refs : argTargets as ⊆ allowed) (sub : denote ρ (analyzeArgs base templates table ae as).1 ⊆ row) :
    Bounds row (fun vs => ArgsOK ds (applied ρ (analyzeArgs base templates table ae as).2) vs ∧
      vs.length = (analyzeArgs base templates table ae as).2.length) (evalArgs dispatch env as) := by
  cases as with
  | nil => exact ⟨by intro i v h; simp at h, rfl⟩
  | cons a as =>
    simp only [analyzeArgs, denote_append, List.append_subset, argTargets] at refs sub ⊢
    apply bounds_bind (expr_bounds baseOK prior calls env ae ok a refs.1 sub.1)
    intro v hv
    apply bounds_bind (args_bounds baseOK prior calls env ae ok as refs.2 sub.2)
    intro vs hvs
    exact ⟨args_cons ρ hv hvs.1, congrArg Nat.succ hvs.2⟩
end
end

/-- Symbolic substitution is sound for each stage, for every admissible assignment to
the original argument profiles. -/
private theorem closed_sound (cap : Nat) (ds : Decls) (base : Base) (baseOK : BaseOK ds base)
    (templates : Table) (prior : ∀ d, SoundAt ds templates d)
    (table : Table) (closed : Closed cap ds base templates table) (depth : Nat)
    (name : String) (args : List Val) (ρ : Nat → StageRows) (ok : ArgsOK ds ρ args) :
    Bounds (denote ρ (table name 0)) (ValOK ds (fun k => denote ρ (table name (k+1))))
      (source (fun n => ds.lookup n) depth name args) := by
  induction depth generalizing name args ρ with
  | zero => trivial
  | succ d ih =>
    simp only [source]
    split
    · trivial
    next f found =>
      split
      · have sub := closed name f found ρ
        apply IORows.widen (List.Subset.refl _) (fun _ hv => ValOK.widen hv (fun k => sub (k+1)))
        exact expr_bounds ds base templates table d ρ _ baseOK prior ih _ _ (formals_env cap ds ρ f.params args ok)
          f.body (program_targets ds name f found) (sub 0)
      · trivial

private theorem knowledge_sound (cap : Nat) (ds : Decls) :
    BaseOK ds (namedBase cap ds) ∧ ∀ d, SoundAt ds (namedTemplates cap ds) d := by
  apply namedBase_preserves cap ds (fun b t => BaseOK ds b ∧ ∀ d, SoundAt ds t d)
  · constructor
    · intro n d vs h
      simp only [initialBase, Nat.add_one_ne_zero, if_false]
      exact IORows.widen (List.Subset.refl _) (fun _ hv => ValOK.top hv) _ (sound_provenance ds d n vs h)
    · intro d n vs ρ h
      simp only [denote_concrete]
      exact IORows.widen (fun e _ => allEffects_mem e) (fun _ hv => ValOK.top hv) _
        (sound_provenance ds d n vs h.valid)
  · rintro base templates ⟨hb,ht⟩
    let table := solve cap ds base templates
    have ht' : ∀ d, SoundAt ds table d := fun d =>
      closed_sound cap ds base hb templates ht table (solve_closed cap ds base templates) d
    refine ⟨?_,ht'⟩
    intro n depth vs ok
    have keep (k : Nat) (e : Effect) (mem : e ∈ base n k)
        (top : e ∈ denote (fun _ _ => allEffects) (table n k)) :
        e ∈ stepBase cap base table n k := mem_stepBase.mpr ⟨mem, fun _ => top⟩
    exact bounds_meet _ (keep 0) (fun _ => ValOK.meet (fun k => keep (k+1))) (hb n depth vs ok)
      (ht' depth n vs _ (args_top ok))

theorem namedBase_sound (cap : Nat) (ds : Decls) : BaseOK ds (namedBase cap ds) :=
  (knowledge_sound cap ds).1

theorem sound (cap : Nat) (ds : Decls) (depth : Nat) (name : String) (args : List Val)
    (ρ : Nat → StageRows) (ok : ArgsOK ds ρ args) :
    Bounds (denote ρ (infer cap ds name 0)) (ValOK ds (fun k => denote ρ (infer cap ds name (k+1))))
      (source (fun n => ds.lookup n) depth name args) :=
  let proofs := knowledge_sound cap ds
  closed_sound cap ds _ proofs.1 _ proofs.2 (infer cap ds) (infer_closed cap ds) depth name args ρ ok

/-- Creation and every subsequent returned invocation have the same effects,
return or error and final host state on both machines. -/
theorem observed (cap : Nat) (ds : Decls) (depth : Nat) (name : String) (args : List Val)
    (ρ : Nat → StageRows) (ok : ArgsOK ds ρ args) (h : Handler σ) (s : σ) :
    StageReport ds (fun k => denote ρ (infer cap ds name k)) depth name args h s :=
  stageReport_of_bounds h s (sound cap ds depth name args ρ ok)

/-- Instantiate each stage with the unconditional bounds of the actual pointers
in the corresponding argument (including pointers stored in pairs). -/
def actualRows (cap : Nat) (ds : Decls) (args : List Val) (i k : Nat) : Row :=
  ((args[i]?).toList.flatMap valueTargets).flatMap fun n => namedBase cap ds n k

theorem actualRows_valid {cap : Nat} {ds : Decls} {args : List Val} (ok : ValidArgs (addressTaken ds) args) :
    ArgsOK ds (actualRows cap ds args) args := by
  intro i v hi
  apply ValOK.of_calls (ok v (List.mem_iff_getElem?.mpr ⟨i,hi⟩))
  intro f hf depth vs hv
  apply applyFn_bounds f vs ((callback_targets hf).trans (ok v (List.mem_iff_getElem?.mpr ⟨i,hi⟩))) hv
  intro n hn actual valid
  have incl (k : Nat) : namedBase cap ds n k ⊆ actualRows cap ds args i k := by
    intro op he
    simp [actualRows, hi]
    exact ⟨n, callback_targets hf hn, he⟩
  exact IORows.widen (incl 0) (fun _ h => h.widen (fun k => incl (k+1))) _
    (namedBase_sound cap ds n depth actual valid)

theorem concrete_observation (cap : Nat) (ds : Decls) (depth : Nat) (name : String)
    (args : List Val) (ok : ValidArgs (addressTaken ds) args) (h : Handler σ) (s : σ) :
    StageReport ds (fun k => denote (actualRows cap ds args) (infer cap ds name k)) depth name args h s :=
  observed cap ds depth name args _ (actualRows_valid ok) h s

/-- A potentially diverging phase has the same finite prefixes on both engines,
and all its events belong to this phase's row. -/
theorem stage_prefix {ds : Decls} {rows : StageRows} {name args} {h : Handler σ} {s : σ}
    (phase : ∀ depth, StageReport ds rows depth name args h s) (events : List Event) :
    let p := fun n => ds.lookup n
    let interpreted := fun n => IOCEK.invoke p n name args
    let compiled := fun n => native (compileProgram p) n name args
    (HasPrefix interpreted h s events ↔ HasPrefix compiled h s events) ∧
    (HasPrefix interpreted h s events → ∀ e ∈ events, e.request.effect ∈ rows 0) := by
  refine ⟨by simp only [native_eq_source, IOCEK.invoke_eq_source], ?_⟩
  rintro ⟨n,tail,he⟩ e mem
  apply (phase n).2.1 e
  rw [← he]
  exact List.mem_append_left _ mem

/-- Observable prefixes of a returned closure include the effects of its saved
operands when its lifted body uses them. -/
theorem callback_prefix {ds : Decls} {rows : StageRows} {fn args} {h : Handler σ} {s : σ}
    (phase : ∀ depth, CallbackReport ds rows depth fn args h s) (events : List Event) :
    let p := fun n => ds.lookup n
    let interpreted := fun n => applyFn (IOCEK.invoke p n) fn args
    let compiled := fun n => applyFn (native (compileProgram p) n) fn args
    (HasPrefix interpreted h s events ↔ HasPrefix compiled h s events) ∧
    (HasPrefix interpreted h s events → ∀ e ∈ events, e.request.effect ∈ rows 0) := by
  refine ⟨by simp only [native_eq_source, IOCEK.invoke_eq_source], ?_⟩
  rintro ⟨n,tail,he⟩ e mem
  apply (phase n).2.1 e
  rw [← he]
  exact List.mem_append_left _ mem

end Risp.IOFactoryRows
