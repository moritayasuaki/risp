import IOFactorySound
import IOArtifact

/-! Ordered, finite list iteration. The interpreter starts an iteration task,
binds one fresh element, evaluates its body, and discards the body result. The
native loop visits the same elements using Rust's consuming list iterator.
Ownership cleanup has no host requests. Both body semantics below use the
existing checked indirect-call and closure semantics. -/

namespace Risp.IOForEach
open IOCompiler IOEffects IORows IOFactoryRows IOCompiler.Observation

/-- The task stack for a single loop body has one evaluation and no pending operands. -/
def interpreterLoop (d : Dispatch) (env : Env) (id : Nat) (body : Expr) : List Val → Tree Val
  | [] => .done .unit
  | v :: rest =>
    (IOCEK.execute d [.eval ((id,v)::env) body] []).bind fun _ =>
      interpreterLoop d env id body rest

/-- A successful native body returns to the iterator. Any error or cutoff exits the loop. -/
def nativeLoop (d : Dispatch) (env : Env) (id : Nat) (body : Rust) : List Val → Tree Val
  | [] => .done .unit
  | v :: rest =>
    (execRust d ((id,v)::env) body).bind fun _ =>
      nativeLoop d env id body rest

theorem loop_compile (p : Program) (depth : Nat) (env : Env) (id : Nat) (body : Expr)
    (values : List Val) :
    nativeLoop (native (compileProgram p) depth) env id (compile body) values =
    interpreterLoop (IOCEK.invoke p depth) env id body values := by
  rw [native_eq_source, IOCEK.invoke_eq_source]
  induction values with
  | nil => rfl
  | cons v vs ih =>
    simp only [nativeLoop, interpreterLoop, IOCEK.eval_stack, Tree.bind_assoc,
      IOCEK.execute, Tree.bind_done, compile_correct, ih]

/-- The VM pushes the element expressions in source order. Its operand stack
is reversed when the collection primitive takes ownership of the elements. -/
def interpreterItems (d : Dispatch) (env : Env) (xs : Args) : Tree (List Val) :=
  (IOCEK.execute d (IOCEK.pushArgs env xs []) []).bind fun stack => .done stack.reverse

def compileItems : Args → List Rust
  | .nil => []
  | .cons x xs => compile x :: compileItems xs

/-- The emitted vector literal evaluates its own element expressions
left to right. It becomes the loop's input only after every element succeeds. -/
def nativeItems (d : Dispatch) (env : Env) : List Rust → Tree (List Val)
  | [] => .done []
  | x :: xs => (execRust d env x).bind fun v =>
    (nativeItems d env xs).bind fun vs => .done (v :: vs)

private theorem items_correct (d : Dispatch) (env : Env) (xs : Args) :
    nativeItems d env (compileItems xs) = evalArgs d env xs := by
  cases xs with
  | nil => rfl
  | cons x xs => simp [compileItems, nativeItems, evalArgs, compile_correct, items_correct d env xs]

theorem list_loop_compile (p : Program) (depth id : Nat) (env : Env) (xs : Args) (body : Expr) :
    (nativeItems (native (compileProgram p) depth) env (compileItems xs)).bind
      (nativeLoop (native (compileProgram p) depth) env id (compile body)) =
    (interpreterItems (IOCEK.invoke p depth) env xs).bind
      (interpreterLoop (IOCEK.invoke p depth) env id body) := by
  rw [funext (loop_compile p depth env id body), native_eq_source, IOCEK.invoke_eq_source]
  simp [items_correct, interpreterItems, IOCEK.args_stack, IOCEK.execute, Tree.bind_assoc]

/-- An arbitrary sequence-producing computation may fail or perform its own
effects before iteration. A successful producer supplies the body contract for
every element. The common row contains producer effects and body effects. -/
theorem loop_bound (d : Dispatch) (env : Env) (id : Nat) (body : Expr)
    (get : Tree (List Val)) (creation invocation : Row)
    (ok : Bounds creation
      (fun vs => ∀ v ∈ vs, Within invocation (evalExpr d ((id,v)::env) body)) get) :
    Within (creation ++ invocation) (get.bind (interpreterLoop d env id body)) := by
  apply bounds_bind (widen (List.subset_append_left creation invocation) (fun _ h => h) _ ok)
  intro vs good
  induction vs with
  | nil => trivial
  | cons v vs ih =>
    simp only [interpreterLoop, IOCEK.eval_stack, Tree.bind_assoc, IOCEK.execute, Tree.bind_done]
    apply bounds_bind (widen (List.subset_append_right creation invocation)
        (fun _ h => h) _ (good v List.mem_cons_self))
    exact fun _ _ => ih (fun w hw => good w (List.mem_cons_of_mem _ hw))

/-- Apply the loop variable to a fixed text, as in the distributed visitor. -/
def visitBody (id : Nat) (text : String) : Expr :=
  .invoke (.place id []) (.cons (.lit (.str text)) .nil)

@[simp] theorem visit_step (d : Dispatch) (env : Env) (id : Nat) (text : String) (v : Val) :
    evalExpr d ((id,v)::env) (visitBody id text) = applyFn d v [.str text] := by
  simp [visitBody, evalExpr, IOCompiler.lookup, project, evalArgs]

/-- The inferred loop rule binds the element to the latent rows of its source
list, then unions evaluation of that list with the body's immediate row. -/
def loopScheme (base : Base) (templates calls : Table) (env : AEnv) (id : Nat)
    (producer : Summary) (body : Expr) : Scheme :=
  producer 0 ++ analyze base templates calls ((id,latent producer)::env) body 0

theorem visit_scheme (base : Base) (templates calls : Table) (env : AEnv)
    (id : Nat) (text : String) (producer : Summary) :
    loopScheme base templates calls env id producer (visitBody id text) = producer 0 ++ producer 1 := by
  simp [loopScheme, visitBody, analyze, analyzeArgs, IOPolyRows.functionItem,
    mkSummary, latent, concrete, valueTargets]

/-- The staged factory contract supplies the invoked row for every closure,
including any saved path or callback arguments. The sequence is supplied as
an effect tree so construction can itself read, write, recover, or fail.
All host replies, intermediate failures and resulting file/output state are
covered by equality of the complete ordered reports. -/
theorem visit_observations (ds : Decls) (depth : Nat) (id : Nat) (text : String)
    (rows : StageRows) (creation : Row) (get : Tree (List Val)) (host : Handler σ) (s : σ)
    (cells : Bounds creation (fun vs => ∀ v ∈ vs, v ∈ callbacks v ∧ ValOK ds rows v) get) :
    let p := fun name => ds.lookup name
    let body := visitBody id text
    let interpreted := get.bind (interpreterLoop (IOCEK.invoke p depth) [] id body)
    let compiled := get.bind (nativeLoop (native (compileProgram p) depth) [] id (compile body))
    observe host compiled s = observe host interpreted s ∧
      (∀ e ∈ (observe host interpreted s).events, e.request.effect ∈ creation ++ rows 0) ∧
      (∀ e ∈ (observe host compiled s).events, e.request.effect ∈ creation ++ rows 0) := by
  dsimp only
  have eq := funext (loop_compile (fun name => ds.lookup name) depth [] id (visitBody id text))
  rw [eq, IOCEK.invoke_eq_source]
  apply And.intro rfl
  rw [and_self]
  apply events_within
  apply loop_bound
  apply widen (List.Subset.refl creation) _ _ cells
  intro vs ok v hv
  rw [visit_step]
  have valid : ValidArgs (addressTaken ds) [.str text] := by simp [ValidArgs, ValidVal, valueTargets]
  have cell := (ok v hv).2.call v (ok v hv).1 depth [.str text] valid
  exact widen (List.Subset.refl _) (fun _ _ => True.intro) _ cell

/-- Instantiate the actual loop rule with a polymorphic producer. The same
inferred scheme bounds every event on both engines. -/
theorem inferred_visit (ds : Decls) (depth id : Nat) (text : String)
    (base : Base) (templates calls : Table) (producer : Summary) (ρ : Nat → StageRows)
    (get : Tree (List Val)) (host : Handler σ) (s : σ)
    (good : Bounds (denote ρ (producer 0)) (fun vs => ∀ v ∈ vs,
        v ∈ callbacks v ∧ ValOK ds (fun k => denote ρ (producer (k+1))) v) get) :
    let p := fun n => ds.lookup n
    let b := visitBody id text
    let inferred := denote ρ (loopScheme base templates calls [] id producer b)
    let x := observe host (get.bind (interpreterLoop (IOCEK.invoke p depth) [] id b)) s
    let y := observe host (get.bind (nativeLoop (native (compileProgram p) depth) [] id (compile b))) s
    y = x ∧ (∀ e ∈ x.events, e.request.effect ∈ inferred) ∧
             (∀ e ∈ y.events, e.request.effect ∈ inferred) := by
  dsimp only
  rw [visit_scheme]
  simpa [denote] using visit_observations ds depth id text
      (fun k => denote ρ (producer (k+1))) (denote ρ (producer 0)) get host s good

/-- Factory calls in a list literal. Each pair names a factory and supplies the
string it can capture, for example a writer's file path. -/
def factoryItems : List (String × String) → Args
  | [] => .nil
  | (f,arg)::tail => .cons (.call f (.cons (.lit (.str arg)) .nil)) (factoryItems tail)

def factoryRow (cap : Nat) (ds : Decls) (f : String) (stage : Nat) : Row :=
  denote (fun _ _ => []) (infer cap ds f stage)

private theorem factoryItems_bound (cap depth : Nat) (ds : Decls) (text : String)
    (fs : List (String × String)) (creation invocation : Row)
    (bound : ∀ f ∈ fs, factoryRow cap ds f.1 0 ⊆ creation ∧ factoryRow cap ds f.1 1 ⊆ invocation) :
    let d := source (fun n => ds.lookup n) depth
    Bounds creation (fun vs => ∀ v ∈ vs, Within invocation (applyFn d v [.str text]))
      (evalArgs d [] (factoryItems fs)) := by
  dsimp only
  induction fs with
  | nil => simp [factoryItems, evalArgs, Bounds]
  | cons f fs ih =>
    obtain ⟨name,arg⟩ := f
    obtain ⟨now,later⟩ := bound (name,arg) List.mem_cons_self
    simp only [factoryItems, evalArgs, evalExpr, Tree.bind_done]
    have ok := sound cap ds depth name [.str arg] (fun _ _ => [])
      (ArgsOK.portable (by simp [valueTargets]))
    apply bounds_bind (widen now (fun _ h => h) _ ok)
    intro v valid
    apply bounds_bind (ih fun w hw => bound w (List.mem_cons_of_mem _ hw))
    intro vs tail w hw
    rcases List.mem_cons.mp hw with eq | mem
    · subst w
      by_cases callable : v ∈ callbacks v
      · exact widen later (fun _ _ => True.intro) _ (valid.call v callable depth [.str text]
          (by simp [ValidArgs, ValidVal, valueTargets]))
      · cases v <;> simp_all [callbacks, applyFn, Within, Bounds]
    · exact tail w mem

/-- Infer both phases from the actual factory declarations. No user-provided
effect contract is required for these lists. The row includes evaluating the
factories and calling each resulting closure with the supplied text. -/
theorem factory_literal_effects (cap depth id : Nat) (ds : Decls) (text : String)
    (fs : List (String × String)) (h : Handler σ) (s : σ) :
    let p := fun n => ds.lookup n
    let make := factoryItems fs
    let b := visitBody id text
    let x := observe h ((interpreterItems (IOCEK.invoke p depth) [] make).bind
      (interpreterLoop (IOCEK.invoke p depth) [] id b)) s
    let y := observe h ((nativeItems (native (compileProgram p) depth) [] (compileItems make)).bind
      (nativeLoop (native (compileProgram p) depth) [] id (compile b))) s
    let row := fs.flatMap (fun f => factoryRow cap ds f.1 0) ++
      fs.flatMap (fun f => factoryRow cap ds f.1 1)
    y = x ∧ (∀ e ∈ x.events, e.request.effect ∈ row) ∧ (∀ e ∈ y.events, e.request.effect ∈ row) := by
  dsimp only
  rw [list_loop_compile, IOCEK.invoke_eq_source, and_self]
  refine ⟨rfl, events_within _ _ _ ?_⟩
  apply loop_bound
  simp only [interpreterItems, IOCEK.args_stack, IOCEK.execute, Tree.bind_assoc,
    Tree.bind_done, List.append_nil, List.reverse_reverse, Tree.bind_pure]
  simp only [visit_step]
  apply factoryItems_bound cap depth ds text fs
  intro f hf
  exact ⟨fun op ho => List.mem_flatMap.mpr ⟨f,hf,ho⟩,
    fun op ho => List.mem_flatMap.mpr ⟨f,hf,ho⟩⟩

/-- For a concrete list, compute a bound from the module's inferred
unconditional row at every reachable callback address, including saved code.
No caller-supplied row contracts are needed for this bound. -/
theorem concrete_callbacks (ds : Decls) (cap depth id : Nat) (text : String) (vs : List Val)
    (valid : ValidArgs (addressTaken ds) vs) (host : Handler σ) (s : σ) :
    let bound := (vs.flatMap valueTargets).flatMap (fun n => namedBase cap ds n 0)
    let p := fun n => ds.lookup n
    let b := visitBody id text
    let x := observe host (interpreterLoop (IOCEK.invoke p depth) [] id b vs) s
    let y := observe host (nativeLoop (native (compileProgram p) depth) [] id (compile b) vs) s
    y = x ∧ ∀ e ∈ x.events, e.request.effect ∈ bound := by
  dsimp only
  rw [loop_compile, IOCEK.invoke_eq_source]
  refine ⟨rfl, events_within _ _ _ ?_⟩
  let row := (vs.flatMap valueTargets).flatMap (fun n => namedBase cap ds n 0)
  apply loop_bound _ [] id (visitBody id text) (.done vs) [] row
  intro v mem
  rw [visit_step]
  have argv : ValidArgs (addressTaken ds) [.str text] := by simp [ValidArgs, ValidVal, valueTargets]
  apply applyFn_bounds v [.str text] (valid v mem) argv
  intro name target args validArgs
  have sub : namedBase cap ds name 0 ⊆ row := fun e he =>
    List.mem_flatMap.mpr ⟨name, List.mem_flatMap.mpr ⟨v, mem, target⟩, he⟩
  exact widen sub (fun _ _ => True.intro) _
    (namedBase_sound cap ds name depth args validArgs)

/-- On success the next callback starts in the exact state left by the
preceding callback, so repeated elements are invoked separately and in order. -/
theorem success_continues (d : Dispatch) (env : Env) (id : Nat) (body : Expr)
    (v result : Val) (tail : List Val) (host : Handler σ) (s after : σ)
    (success : run host (evalExpr d ((id,v)::env) body) s = (.ok result, after)) :
    run host (interpreterLoop d env id body (v :: tail)) s =
      run host (interpreterLoop d env id body tail) after := by
  simp only [interpreterLoop, IOCEK.eval_stack, Tree.bind_assoc, IOCEK.execute, Tree.bind_done,
    run_bind, success]

/-- A failed iteration preserves precisely the state returned by that callback,
even when the handler performed a partial write. The tail receives no request. -/
theorem failure_stops (d : Dispatch) (env : Env) (id : Nat) (body : Expr)
    (v : Val) (tail : List Val) (host : Handler σ) (s after : σ) (error : String)
    (failure : run host (evalExpr d ((id,v)::env) body) s = (.error error, after)) :
    run host (interpreterLoop d env id body (v :: tail)) s = (.error error, after) := by
  simp only [interpreterLoop, IOCEK.eval_stack, Tree.bind_assoc, IOCEK.execute, Tree.bind_done,
    run_bind, failure]

/-- Check the binding positions and argument of the distributed visitor from
its actual UTF-8 source. Other declarations in the example supply callbacks;
their ordinary Rust processing is exercised by the native regression. -/
private def parseVisit : IOReader.Tree → Option String
  | .group [.atom "def" _, .atom "visit" _, .group [] _,
      .group [.group [.atom xs _, .group [.atom "List" _, .group
        [.atom "Fn" _, .group [.atom "String" _] _, .atom "Unit" _] _] _] _] _,
      .atom "Unit" _, .group [.atom "for-each" _, .atom f _, .atom seq _,
        .group [.atom "invoke" _, .atom callee _, .text text _] _] _] _ =>
    if seq == xs && callee == f then some text else none
  | _ => none

def source := include_str "../../examples/foreach-callbacks.risp"

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
set_option cbv.maxSteps 2000000 in
theorem example_source :
    (IOReader.read source.toUTF8).toOption.map (·.filterMap parseVisit) = some ["雪"] := by
  rw [IOReader.read_toUTF8]
  cbv

/-- Looking up the list formal is pure; immediately invoking its element uses
stage zero of formal zero, which the Rust CLI prints as `((row 0))`. -/
theorem example_inferred_row (base : Base) (templates table : Table) :
    loopScheme base templates table [] 1
      (mkSummary [] (fun k => [.param 0 k])) (visitBody 1 "雪") = [.param 0 0] := by
  rw [visit_scheme]; rfl

theorem source_inferred_row (base : Base) (templates table : Table) :
    ((IOReader.read source.toUTF8).toOption.map (·.filterMap parseVisit)).map
      (fun texts => texts.map (fun text => loopScheme base templates table [] 1
        (mkSummary [] (fun k => [.param 0 k])) (visitBody 1 text))) = some [[.param 0 0]] := by
  rw [example_source]
  simp [example_inferred_row]

/-- The native visitor consumes the list parameter and calls each callable with the
same host. Its body is emitted by the checked expression renderer. -/
def renderVisit (functionId : Nat) (text : String) : Except String String := do
  let abi : IOFront.ABI := .closureHost
  let callback := IOFront.Ty.fnTy [.str] .unit
  let call ← IOArtifact.renderLocal abi [(1,callback)] (compile (visitBody 1 text))
  let params := abi.params ["x0: Vec<" ++ callback.rust abi ++ ">"] "host: &mut dyn HostIo"
  return s!"fn g{functionId}({params}) -> {abi.result "()"} " ++
    "{\n    Ok(for x1 in x0 { " ++ call ++ "; })\n}\n"

def visitorRust := include_str "../../conformance/foreach-visitor.rs"

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
/-- Read the callback use from the checked-in source and compare the complete
visitor definition with the same bytes required of the production emitter. -/
theorem source_visitor_bytes :
    ((IOReader.read source.toUTF8).toOption.map (·.filterMap parseVisit)).bind
      (fun texts => texts.mapM (fun text => (renderVisit 2 text).toOption)) =
    some [visitorRust] := by
  rw [example_source]
  cbv

end Risp.IOForEach
