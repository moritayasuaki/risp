import IORefinement

/-! The two decisions that control the backup are read directly from the shipped
Risp module. The traversal theorem composes them with a read-only planning tree
and accounts for failing host requests as well as successful copies. -/
namespace Risp.BackupPolicy
open IOEffects IOCompiler IOCompiler.Observation IORows HostEffects

private def two (a b : Expr) := Args.cons a (.cons b .nil)
private def loc (i : Nat) := Expr.place i []
private def recent : Decl := ⟨[0,1,2], .branch
  (.scalar .strEq (two (loc 0) (.lit (.str "file"))))
  (.scalar .signedGe (two (loc 1) (loc 2))) (.lit (.boolean false))⟩

private def applyEntry : Decl := ⟨[0,1,2,3], .branch (loc 0)
  (.host .print 244 (.cons (loc 1) .nil))
  (.block (.dropThen (.host .makeDir 270 (.cons (loc 3) .nil))
      (.dropThen (.host .replaceCopy 299 (two (.scalar .concat (two (loc 1) (.lit (.str "")))) (loc 2)))
        (.host .print 358 (.cons (loc 1) .nil)))))⟩

def sourceText := include_str "backup-policy.risp"
@[irreducible] def image := (IOFront.prepare sourceText.toUTF8).toOption.map IOFront.Module.decls

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
set_option cbv.maxSteps 4000000 in
private theorem checked : image = some [("backup-recent",recent),("backup-apply",applyEntry)] := by
  unfold image IOFront.prepare
  rw [IOReader.read_toUTF8]
  cbv

def program : Program := fun name => image.bind (·.lookup name)

def selected (kind : String) (modified cutoff : Int64) : Bool :=
  kind == "file" && decide (modified ≥ cutoff)

/-- The exact cutoff is included and a non-file is always skipped. -/
theorem selection (kind : String) (modified cutoff : Int64) (depth : Nat) :
    let args := [Val.str kind, .signed modified, .signed cutoff]
    let answer := Tree.done (Val.boolean (selected kind modified cutoff))
    IOCEK.invoke program (depth+1) "backup-recent" args = answer ∧
    native (compileProgram program) (depth+1) "backup-recent" args = answer := by
  dsimp only
  rw [IOCEK.invoke_eq_source,native_eq_source]
  have entry : program "backup-recent" = some recent := by rw [program,checked]; rfl
  simp only [source,entry,and_self]
  cases equal : (kind == "file") <;>
    simp [recent,loc,two,evalExpr,evalArgs,lookup,project,evalScalar,scalarResult,Scalar.val,
      choose,equal,selected,List.lookup]

structure Entry where
  path : String
  target : String
  parent : String

/-- One candidate from an ordered glob, with the host's metadata and the outcome
of checking that its destination is admissible and outside the output subtree. -/
structure Candidate extends Entry where
  kind : String
  modified : Int64
  permitted : Bool

def chosen (cutoff : Int64) (c : Candidate) : Bool := selected c.kind c.modified cutoff && c.permitted

def chooseFiles (d : Dispatch) (cutoff : Int64) : List Candidate → Tree (List Entry)
  | [] => .done []
  | c :: cs =>
    (d "backup-recent" [.str c.kind,.signed c.modified,.signed cutoff]).bind fun v =>
      (chooseFiles d cutoff cs).bind fun tail =>
        .done (if v = .boolean true ∧ c.permitted then c.toEntry :: tail else tail)

private theorem manifest (d : Dispatch) (cutoff : Int64)
    (policy : ∀ c : Candidate, d "backup-recent" [.str c.kind,.signed c.modified,.signed cutoff] =
      .done (.boolean (selected c.kind c.modified cutoff))) (cs : List Candidate) :
    chooseFiles d cutoff cs = .done ((cs.filter (chosen cutoff)).map Candidate.toEntry) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    cases h : selected c.kind c.modified cutoff <;> cases p : c.permitted <;>
      simp [chooseFiles,policy,ih,chosen,h,p]

/-- For every ordered sequence of metadata and path-check replies, both engines
select precisely the same files in the same order, including timestamp ties. -/
theorem same_manifest (cutoff : Int64) (cs : List Candidate) (depth : Nat) :
    let expected := Tree.done ((cs.filter (chosen cutoff)).map Candidate.toEntry)
    chooseFiles (IOCEK.invoke program (depth+1)) cutoff cs = expected ∧
    chooseFiles (native (compileProgram program) (depth+1)) cutoff cs = expected :=
  ⟨manifest _ _ (fun c => (selection c.kind c.modified cutoff depth).1) cs,
   manifest _ _ (fun c => (selection c.kind c.modified cutoff depth).2) cs⟩

def action (preview : Bool) (e : Entry) : Tree Val :=
  if preview then .ask (.print e.path) (fun _ => .done .unit) (some 244)
  else .ask (.makeDir e.parent) (fun _ =>
    .ask (.replaceCopy e.path e.target) (fun _ =>
      .ask (.print e.path) (fun _ => .done .unit) (some 358)) (some 299)) (some 270)

private def inputs (preview : Bool) (e : Entry) : List Val :=
  [.boolean preview,.str e.path,.str e.target,.str e.parent]

/-- A preview issues one stdout request. A real run reports a path after its replacement succeeds. -/
theorem application (preview : Bool) (e : Entry) (depth : Nat) :
    IOCEK.invoke program (depth+1) "backup-apply" (inputs preview e) = action preview e ∧
    native (compileProgram program) (depth+1) "backup-apply" (inputs preview e) = action preview e := by
  rw [IOCEK.invoke_eq_source,native_eq_source]
  have entry : program "backup-apply" = some applyEntry := by rw [program,checked]; rfl
  simp only [source,entry,and_self]
  cases preview <;> simp [applyEntry,action,inputs,two,loc,evalExpr,evalArgs,lookup,project,
    choose,primitive,deliver,evalScalar,scalarResult,Scalar.val,List.lookup] <;> first | rfl | exact ⟨rfl,rfl⟩

def applyAll (next : Entry → Tree Val) : List Entry → Tree Unit
  | [] => .done ()
  | e :: es => (next e).bind fun _ => applyAll next es

/-- For any common planning interaction, including validation failures, the two engines agree
on stdout, diagnostics, the sequence of host requests, and the resulting device state. -/
theorem observations (plan : Tree (List Entry)) (preview : Bool) (h : Handler σ)
    (s : σ) (depth : Nat) :
    observe h (plan.bind (applyAll fun e => IOCEK.invoke program (depth+1) "backup-apply" (inputs preview e))) s =
    observe h (plan.bind (applyAll fun e => native (compileProgram program) (depth+1) "backup-apply" (inputs preview e))) s := by
  simp only [IOCEK.invoke_eq_source,native_eq_source]

private theorem preview_row (es : List Entry) : Within previewEffects (applyAll (action true) es) := by
  induction es with
  | nil => trivial
  | cons e es ih =>
    change Within previewEffects ((action true e).bind _)
    apply bounds_bind (p := fun _ => True)
    · exact ⟨by simp [previewEffects,Request.effect],fun _ => True.intro⟩
    · exact fun _ _ => ih

private theorem diskUnchanged (t : Tree α) (w : World) (ok : Within previewEffects t) :
    diskImage (observe handle t w).state.toDevices = diskImage w.toDevices := by
  induction t generalizing w with
  | done | failed | cutoff => rfl
  | ask q k site ih =>
    have unchanged := preview_handle q w ok.1
    cases eqn : handle q w with
    | mk answer next =>
      rw [eqn] at unchanged
      cases answer with
      | error err => simpa [observe,eqn] using unchanged
      | ok r => simpa [observe,eqn] using (ih r next (ok.2 r)).trans unchanged

/-- No file contents, directory entries or namespace indices change, even when a preview
stops partway through its output. The read-only planning premise is checked separately
against the executable planner's inferred row. -/
theorem dry_run (plan : Tree (List Entry)) (readOnly : Within previewEffects plan) (w : World)
    (depth : Nat) :
    let preview := fun (d : Dispatch) => plan.bind (applyAll fun e => d "backup-apply" (inputs true e))
    diskImage (observe handle (preview (IOCEK.invoke program (depth+1))) w).state.toDevices = diskImage w.toDevices ∧
    diskImage (observe handle (preview (native (compileProgram program) (depth+1))) w).state.toDevices = diskImage w.toDevices := by
  dsimp only
  have interpreted (e : Entry) := (application true e depth).1
  have compiled (e : Entry) := (application true e depth).2
  simp only [interpreted,compiled,and_self]
  exact diskUnchanged _ _ (bounds_bind readOnly (fun es _ => preview_row es))

end Risp.BackupPolicy
