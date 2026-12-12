import LFWriteContract

/-! A reusable LF judgment for one file write, indexed by its public target,
destination and text. Reflection runs on the checked declaration used by both
execution models. Argument indices refer to positions, independently of names. -/
namespace Risp.FileWrite
open IOCompiler IOEffects IOCompiler.Observation HostEffects
open LF (Term)

inductive Text where
  | arg (i : UInt32)
  | str (s : String)
  | cat (left right : Text)
  deriving Repr, DecidableEq, Inhabited

def Text.eval (args : Nat → String) : Text → String
  | .arg i => args i.toNat
  | .str s => s
  | .cat a b => Text.eval args a ++ Text.eval args b

def Text.term : Text → Term
  | .arg i => .app (.rule "#write-arg") (.word i)
  | .str s => .rule ("#write-str/" ++ s)
  | .cat a b => .app (.app (.rule "#write-cat") a.term) b.term

def identityKey (f : String) := "#write-target/" ++ f
def proofKey (f : String) := "#by-write/" ++ f

def claim (f : String) (path text : Text) : Term :=
  .app (.app (.app (.family "WritesFile") (.rule (identityKey f))) path.term) text.term

theorem Text.term_inj {a b : Text} (eq : a.term = b.term) : a = b := by
  induction a generalizing b with
  | arg i => cases b <;> simp_all [Text.term]
  | str s => cases b <;> simp_all [Text.term]
  | cat x y hx hy =>
    cases b with
    | arg | str => simp [Text.term] at eq
    | cat u v =>
      have h : x.term = u.term ∧ y.term = v.term := by simpa [Text.term] using eq
      rw [hx h.1, hy h.2]

theorem claim_inj {f g a b c d} (h : claim f a b = claim g c d) : f = g ∧ a = c ∧ b = d := by
  simp [claim,identityKey] at h
  exact ⟨h.1.1, Text.term_inj h.1.2, Text.term_inj h.2⟩

/-- LF constants for constructing expressions, including quoted UTF-8 strings.
The type of an expression constructor is independent of the target program. -/
def exprRule (key : String) : Option Term :=
  if key == "#write-arg" then some (.pi (.family "Word") (.family "WriteExpr"))
  else if key == "#write-cat" then some (.pi (.family "WriteExpr")
    (.pi (.family "WriteExpr") (.family "WriteExpr")))
  else if key.startsWith "#write-str/" then some (.family "WriteExpr")
  else none

abbrev Slots := Nat → Option UInt32
def slotMap (ids : List Nat) (indices : List UInt32) : Slots :=
  fun id => (ids.zip indices).lookup id

def Fits (slots : Slots) (env : Env) (args : Nat → String) : Prop :=
  ∀ id i, slots id = some i → lookup env id [] = .done (.str (args i.toNat))

theorem slotMap_ok (ids : List Nat) (indices : List UInt32) (args : Nat → String) :
    Fits (slotMap ids indices) (ids.zip (indices.map fun i => Val.str (args i.toNat))) args := by
  intro id i h
  dsimp [slotMap] at h
  unfold lookup
  induction ids generalizing indices with
  | nil => simp at h
  | cons x xs ih =>
    cases indices with
    | nil => simp at h
    | cons y ys =>
      by_cases e : id = x
      · subst x
        simp at h
        subst i
        simp [project]
      · have diff : (id == x) = false := beq_eq_false_iff_ne.mpr e
        simpa [List.lookup, diff] using ih ys (by simpa [List.lookup, diff] using h)

/-- Cache the expanded size at every binding. A chain of concatenations can
otherwise duplicate an earlier local exponentially before LF conversion. -/
private structure Symbolic where
  expr : Text
  nodes : Nat

private abbrev Locals := Nat → Option Symbolic

private def inputs (slots : Slots) : Locals := fun id =>
  (slots id).map fun i => ⟨.arg i,1⟩

private def extend (locals : Locals) (id : Nat) (x : Symbolic) : Locals :=
  fun j => if j == id then some x else locals j

private def Interprets (locals : Locals) (env : Env) (args : Nat → String) : Prop :=
  ∀ id x, locals id = some x → lookup env id [] = .done (.str (Text.eval args x.expr))

private theorem inputs_ok (fits : Fits slots env args) : Interprets (inputs slots) env args := by
  intro id x found
  obtain ⟨i,h,rfl⟩ := Option.map_eq_some_iff.mp found
  exact fits id i h

private theorem extend_ok (ok : Interprets locals env args) (id : Nat) (x : Symbolic) :
    Interprets (extend locals id x) ((id, .str (Text.eval args x.expr)) :: env) args := by
  intro j y hy
  by_cases eq : j = id
  · subst j
    simp [extend] at hy
    subst y
    simp [lookup,project]
  · have diff : (j == id) = false := beq_eq_false_iff_ne.mpr eq
    simpa [lookup,List.lookup,diff] using ok j y (by simpa [extend,diff] using hy)

private structure Operand (locals : Locals) (e : Expr) where
  value : Symbolic
  sound : ∀ dispatch env args, Interprets locals env args →
    evalExpr dispatch env e = .done (.str (Text.eval args value.expr))

private def operand (locals : Locals) : (e : Expr) → Option (Operand locals e)
  | .place id [] => do
    let x ← (locals id).attach
    return ⟨x.val,fun _ _ _ ok => ok id x.val x.property⟩
  | .lit (.str s) => some ⟨⟨.str s,1⟩, fun _ _ _ _ => rfl⟩
  | .scalar .concat (.cons a (.cons b .nil)) => do
    let x ← operand locals a
    let y ← operand locals b
    let nodes := 1 + x.value.nodes + y.value.nodes
    guard (nodes ≤ 4096)
    return ⟨⟨.cat x.value.expr y.value.expr,nodes⟩, by
      intro dispatch env args fits
      simp [evalExpr,evalArgs,x.sound dispatch env args fits,y.sound dispatch env args fits,
        evalScalar,scalarResult,Scalar.val,Text.eval]⟩
  | _ => none

private structure Write (locals : Locals) (e : Expr) where
  site : Nat
  path : Text
  text : Text
  sound : ∀ dispatch env args, Interprets locals env args →
    evalExpr dispatch env e = WriteContract.written site (Text.eval args path) (Text.eval args text)

private def writeOf (locals : Locals) : (e : Expr) → Option (Write locals e)
  | .block body => do
    let w ← writeOf locals body
    return ⟨w.site,w.path,w.text,w.sound⟩
  | .bind id "String" rhs body => do
    let x ← operand locals rhs
    let w ← writeOf (extend locals id x.value) body
    return ⟨w.site,w.path,w.text,by
      intro dispatch env args ok
      simp [evalExpr,x.sound dispatch env args ok,w.sound dispatch _ args (extend_ok ok id x.value)]⟩
  | .host .writeFile ⟨site,false⟩ (.cons a (.cons b .nil)) => do
    let dest ← operand locals a
    let body ← operand locals b
    return ⟨site,dest.value.expr,body.value.expr,by
      intro dispatch env args fits
      simp [evalExpr,evalArgs,dest.sound dispatch env args fits,body.sound dispatch env args fits,
        primitive,deliver,WriteContract.written]⟩
  | _ => none

def readWrite (slots : Slots) (e : Expr) : Option (Nat × Text × Text) :=
  (writeOf (inputs slots) e).map fun w => (w.site,w.path,w.text)

theorem readWrite_sound {slots e site path text env args}
    (h : readWrite slots e = some (site,path,text)) (ok : Fits slots env args) (dispatch : Dispatch) :
    evalExpr dispatch env e = WriteContract.written site (Text.eval args path) (Text.eval args text) := by
  unfold readWrite at h
  cases hw : writeOf (inputs slots) e with
  | none => simp [hw] at h
  | some w =>
    simp [hw] at h
    obtain ⟨rfl,rfl,rfl⟩ := h
    exact w.sound dispatch env args (inputs_ok ok)

/-- Check every input position before converting to the LF Word index. -/
def positions (arity : Nat) := (List.range arity).map UInt32.ofNat

def eligible (m : IOFront.Module) (f : String) : Bool :=
  match m.find? (·.name == f) with
  | some d => d.isPublic && d.generics.isEmpty && d.params.all (· == .str) && d.result == .unit
  | none => false

structure Direct (m : IOFront.Module) (f : String) where
  decl : IOCompiler.Decl
  found : IOArtifact.program m f = some decl
  bound : decl.params.length ≤ UInt32.size
  site : Nat
  path : Text
  text : Text
  checked : readWrite (slotMap decl.params (positions decl.params.length)) decl.body =
    some (site,path,text)

def derive (m : IOFront.Module) (f : String) : Option (Direct m f) := do
  guard (eligible m f)
  let d ← (IOArtifact.program m f).attach
  if bound : d.val.params.length ≤ UInt32.size then
    let w ← (readWrite (slotMap d.val.params (positions d.val.params.length)) d.val.body).attach
    return ⟨d.val,d.property,bound,w.val.1,w.val.2.1,w.val.2.2,w.property⟩
  else none

def ruleType (m : IOFront.Module) (names : List String) (internal : String) : Option Term :=
  match names.find? (fun f => proofKey f == internal) with
  | some f => (derive m f).map fun d => claim f d.path d.text
  | none =>
    match names.find? (fun f => identityKey f == internal) with
    | some f => if eligible m f then some (.family "WriteTarget") else none
    | none => exprRule internal

/-- Every list of input strings of the declaration's arity produces exactly
one request, including its site and continuation for every admissible reply. -/
def Writes (m : IOFront.Module) (f : String) (path text : Text) : Prop :=
  ∃ d site, IOArtifact.program m f = some d ∧ ∀ depth (values : List String),
    values.length = d.params.length →
    let result := WriteContract.written site (Text.eval (fun i => values[i]?.getD "") path)
      (Text.eval (fun i => values[i]?.getD "") text)
    IOCEK.invoke (IOArtifact.program m) (depth+1) f (values.map Val.str) = result ∧
    native (compileProgram (IOArtifact.program m)) (depth+1) f (values.map Val.str) = result

theorem derive_sound (d : Direct m f) : Writes m f d.path d.text := by
  refine ⟨d.decl,d.site,d.found,?_⟩
  intro depth values len
  let get := fun i : Nat => values[i]?.getD ""
  have inst : (positions d.decl.params.length).map (fun i => Val.str (get i.toNat)) =
      values.map Val.str := by
    apply List.ext_getElem
    · simp [positions,len]
    · intro i hi hj
      have small : i < UInt32.size := Nat.lt_of_lt_of_le (by simpa [positions] using hi) d.bound
      simp [get,positions,Nat.mod_eq_of_lt small,
        List.getElem?_eq_getElem (by simpa using hj : i < values.length)]
  have fits := slotMap_ok d.decl.params (positions d.decl.params.length) get
  rw [inst] at fits
  have executed := readWrite_sound d.checked fits (source (IOArtifact.program m) depth)
  rw [IOCEK.invoke_eq_source, native_eq_source, source,d.found]
  simpa [len,get] using And.intro executed executed

theorem ruleType_sound {m names internal f path text}
    (accepted : ruleType m names internal = some (claim f path text)) :
    f ∈ names ∧ Writes m f path text := by
  unfold ruleType at accepted
  cases h : names.find? (fun n => proofKey n == internal) with
  | some n =>
    cases hd : derive m n with
    | none => simp [h,hd] at accepted
    | some d =>
      have eq : claim n d.path d.text = claim f path text := by simpa [h,hd] using accepted
      obtain ⟨rfl,rfl,rfl⟩ := claim_inj eq
      exact ⟨List.mem_of_find?_eq_some h,derive_sound d⟩
  | none =>
    cases hi : names.find? (fun n => identityKey n == internal) with
    | none =>
      simp [h,hi,exprRule,claim] at accepted
      split at accepted <;> (try split at accepted) <;> (try split at accepted) <;> simp_all
    | some n => cases ha : eligible m n <;> simp [h,hi,ha,claim] at accepted

/-- For any two trees with this one request, the restricted host updates only
the named path on a permitted, fault-free write. -/
theorem restricted_allowed {i c : Tree Val} (hi : i = WriteContract.written site path text)
    (hc : c = WriteContract.written site path text) (g : RestrictedIO.Grants) (w : World)
    (allowed : g.write path = true) (noFault : w.schedule = []) :
    let ir := observe (RestrictedIO.handler g) i w
    let cr := observe (RestrictedIO.handler g) c w
    cr = ir ∧ ir.result = some (.ok .unit) ∧ ir.state.files = store w.files path (bytes text) := by
  subst i; subst c
  simp [WriteContract.written,observe, RestrictedIO.handler, RestrictedIO.dispatch,allowed,noFault,deviceWrite]

theorem restricted_denied {i c : Tree Val} (hi : i = WriteContract.written site path text)
    (hc : c = WriteContract.written site path text) (g : RestrictedIO.Grants) (w : World)
    (denied : g.write path = false) :
    let ir := observe (RestrictedIO.handler g) i w
    let cr := observe (RestrictedIO.handler g) c w
    cr = ir ∧ ir.state.files = w.files ∧
      ir.result = some (.error (locatedError (.writeFile path text) (some site) "permission denied")) := by
  subst i; subst c
  simp [WriteContract.written,observe, RestrictedIO.handler, RestrictedIO.dispatch,denied]

#print axioms ruleType_sound
#print axioms restricted_allowed
#print axioms restricted_denied
end Risp.FileWrite
