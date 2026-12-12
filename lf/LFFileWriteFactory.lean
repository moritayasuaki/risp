import LFFileWrite
import IOFactorySound

/-! A two-stage file contract numbers the factory arguments first and the
callback arguments second. The hidden parameters of the lifted closure can
select, omit, or reorder factory inputs. Reflection follows their actual slots. -/
namespace Risp.FileWriteFactory
open IOCompiler IOCompiler.Observation IOEffects HostEffects

abbrev EventLog := Option (Nat × String)

def afterLog (log : EventLog) (next : Tree Val) : Tree Val :=
  match log with
  | none => next
  | some (site,msg) => .ask (.eprint msg) (fun _ => next) (some site)

private abbrev Slots := FileWrite.Slots
private def values (indices : List UInt32) (args : Nat → String) : List Val :=
  indices.map (fun i => .str (args i.toNat))

private abbrev Agrees := FileWrite.Fits

private def readCaptures (slots : Slots) : Args → Option (List UInt32)
  | .nil => some []
  | .cons (.place id []) rest => do return (← slots id) :: (← readCaptures slots rest)
  | _ => none

private theorem readCaptures_sound (slots : Slots) (dispatch : Dispatch) (args : Nat → String)
    (env : Env) (ok : Agrees slots env args) (captured : Args) (indices : List UInt32)
    (h : readCaptures slots captured = some indices) :
    evalArgs dispatch env captured = .done (values indices args) := by
  cases captured with
  | nil => simp [readCaptures] at h; subst indices; rfl
  | cons e es =>
    cases e <;> try simp [readCaptures] at h
    case place id path =>
      cases path <;> try simp [readCaptures] at h
      case nil =>
        cases si : slots id with
        | none => simp [si] at h
        | some i =>
          cases sr : readCaptures slots es with
          | none => simp [si,sr] at h
          | some tail =>
            simp [si,sr] at h
            subst indices
            simp [evalArgs,evalExpr,ok id i si,readCaptures_sound slots dispatch args env ok es tail sr,values]

private structure Item (slots : Slots) (expr : Expr) where
  target : String
  captures : List UInt32
  sound : ∀ (dispatch : Dispatch) (env : Env) (args : Nat → String), Agrees slots env args →
    evalExpr dispatch env expr = .done (packClosure target (values captures args))

private def readItem (slots : Slots) : (expr : Expr) → Option (Item slots expr)
  | .fnVal name _ => some ⟨name, [], by intros; rfl⟩
  | .close name _ caps => do
    let is ← (readCaptures slots caps).attach
    return ⟨name,is.val,by
      intro dispatch env args ok
      simp [evalExpr, readCaptures_sound slots dispatch args env ok caps is.val is.property]⟩
  | _ => none

private structure Creation (slots : Slots) (expr : Expr) where
  target : String
  captures : List UInt32
  log : EventLog
  sound : ∀ (dispatch : Dispatch) (env : Env) (args : Nat → String), Agrees slots env args →
    evalExpr dispatch env expr = afterLog log (.done (packClosure target (values captures args)))

private def readCreation (slots : Slots) : (expr : Expr) → Option (Creation slots expr)
  | .block (.dropThen (.host .eprint ⟨site,false⟩ (.cons (.lit (.str msg)) .nil)) body) => do
    let item ← readItem slots body
    return ⟨item.target, item.captures, some (site,msg), by
      intro dispatch env args ok
      change (Tree.ask (.eprint msg) (fun _ => .done Val.unit) (some site)).bind
        (fun _ => evalExpr dispatch env body) = _
      simp [Tree.bind_ask,item.sound dispatch env args ok,afterLog]⟩
  | expr => do
    let item ← readItem slots expr
    return ⟨item.target,item.captures,none,item.sound⟩

/-- The ordinary function returns a callback on immutable string arguments.
The source front end has already checked ownership of each capture. -/
def interface (m : IOFront.Module) (f : String) : Option (Nat × Nat) := do
  let d ← m.find? (·.name == f)
  guard (d.isPublic && d.generics.isEmpty && d.params.all (· == .str))
  let .fnTy ps .unit := d.result | none
  guard (ps.all (· == .str))
  return (d.params.length,ps.length)

private def indices (start n : Nat) : Option {is : List UInt32 // is.map UInt32.toNat = List.range' start n} :=
  let order := List.range' start n
  let is := order.map UInt32.ofNat
  if h : is.map UInt32.toNat = order then some ⟨is,h⟩ else none

/-- The values supplied by the caller, in their public positional order. -/
def atArgs (start n : Nat) (args : Nat → String) : List Val :=
  (List.range' start n).map (fun i => .str (args i))

private theorem values_order (args : Nat → String) {is : List UInt32} (h : is.map UInt32.toNat = List.range' start n) :
    values is args = atArgs start n args := by
  simp [atArgs,← h,values,List.map_map,Function.comp_def]


def fromArgs (args : List String) (i : Nat) := args[i]?.getD ""

private theorem first_args (xs : List String) :
    atArgs 0 xs.length (fromArgs xs) = xs.map Val.str := by
  apply List.ext_getElem
  · simp [atArgs]
  · intro i hi hj
    simp [atArgs, fromArgs, List.getElem?_eq_getElem (by simpa using hj : i < xs.length)]

private theorem later_args (xs ys : List String) :
    atArgs xs.length ys.length (fromArgs (xs ++ ys)) = ys.map Val.str := by
  apply List.ext_getElem
  · simp [atArgs]
  · intro i hi hj
    have h : i < ys.length := by simpa using hj
    simp [atArgs,fromArgs,List.getElem?_append_right,
      List.getElem?_eq_getElem h]

structure Plan where
  factoryArity : Nat
  callbackArity : Nat
  target : String
  captures : List UInt32
  log : EventLog
  site : Nat

def Plan.saved (p : Plan) (args : List String) : Val :=
  packClosure p.target (values p.captures (fromArgs args))

/-- For every factory input, creation returns the specified closure. The
same closure accepts any number of independently chosen callback invocations.
The only write is indexed by the two original groups of public arguments. -/
structure Behavior (m : IOFront.Module) (f : String) (path text : FileWrite.Text) (p : Plan) : Prop where
  interfaceOK : interface m f = some (p.factoryArity,p.callbackArity)
  create : ∀ depth xs, xs.length = p.factoryArity →
    let result := afterLog p.log (.done (p.saved xs))
    IOCEK.invoke (IOArtifact.program m) (depth+1) f (xs.map Val.str) = result ∧
    native (compileProgram (IOArtifact.program m)) (depth+1) f (xs.map Val.str) = result
  invoke : ∀ depth xs ys, xs.length = p.factoryArity → ys.length = p.callbackArity →
    let args := fromArgs (xs ++ ys)
    let result := WriteContract.written p.site (FileWrite.Text.eval args path) (FileWrite.Text.eval args text)
    applyFn (IOCEK.invoke (IOArtifact.program m) (depth+1)) (p.saved xs) (ys.map Val.str) = result ∧
    applyFn (native (compileProgram (IOArtifact.program m)) (depth+1)) (p.saved xs) (ys.map Val.str) = result

private theorem both_calls {p : Program} (found : p f = some d) (depth : Nat) (vs : List Val)
    (arity : d.params.length = vs.length)
    (run : ∀ dispatch, evalExpr dispatch (d.params.zip vs) d.body = t) :
    IOCEK.invoke p (depth+1) f vs = t ∧ native (compileProgram p) (depth+1) f vs = t := by
  rw [IOCEK.invoke_eq_source,native_eq_source,source,found]
  simp [arity,run]

private theorem capture_prefix (xs ys : List String) (is : List UInt32)
    (bound : ∀ i ∈ is, i.toNat < xs.length) :
    values is (fromArgs xs) = values is (fromArgs (xs ++ ys)) := by
  unfold values
  apply List.map_congr_left
  intro i hi
  simp [fromArgs,List.getElem?_append_left (bound i hi)]

structure Witness (m : IOFront.Module) (f : String) where
  plan : Plan
  path : FileWrite.Text
  text : FileWrite.Text
  sound : Behavior m f path text plan

/-- Read the maker and its private lifted definition from the same dispatch
table used by the interpreter and the compiler. The capture prefix of the
lifted declaration gets its indices from the maker's actual capture places. -/
def derive (m : IOFront.Module) (f : String) : Option (Witness m f) := do
  let sig ← (interface m f).attach
  let n := sig.val.1
  let k := sig.val.2
  let outer ← indices 0 n
  let inner ← indices n k
  let factory ← (IOArtifact.program m f).attach
  let c ← readCreation (FileWrite.slotMap factory.val.params outer.val) factory.val.body
  let lifted ← m.find? (·.name == c.target)
  guard (!lifted.isPublic && lifted.generics.isEmpty &&
    lifted.captureCount == c.captures.length && lifted.result == .unit &&
    lifted.params == List.replicate (c.captures.length + k) IOFront.Ty.str)
  let cb ← (IOArtifact.program m c.target).attach
  let slots := FileWrite.slotMap cb.val.params (c.captures ++ inner.val)
  let w ← (FileWrite.readWrite slots cb.val.body).attach
  if sizes : factory.val.params.length = outer.val.length ∧
      cb.val.params.length = (c.captures ++ inner.val).length ∧ ∀ i ∈ c.captures, i.toNat < n then
    let plan : Plan := ⟨n,k,c.target,c.captures,c.log,w.val.1⟩
    return ⟨plan,w.val.2.1,w.val.2.2,by
      refine ⟨sig.property,?_,?_⟩
      · intro depth xs hx
        change xs.length = n at hx
        have inputs : values outer.val (fromArgs xs) = xs.map Val.str := by
          rw [values_order _ outer.property, ← hx, first_args]
        rw [← inputs]
        apply both_calls factory.property
        · simp [values,sizes.1]
        · intro dispatch
          exact c.sound dispatch _ _ (FileWrite.slotMap_ok _ _ _)
      · intro depth xs ys hx hy
        change xs.length = n at hx
        change ys.length = k at hy
        let args := fromArgs (xs ++ ys)
        have innerInputs : values inner.val args = ys.map Val.str := by
          rw [values_order _ inner.property, ← hx, ← hy, later_args]
        have captures := capture_prefix xs ys c.captures (by simpa [hx] using sizes.2.2)
        have inputs : values c.captures (fromArgs xs) ++ ys.map Val.str =
            values (c.captures ++ inner.val) args := by
          rw [captures, ← innerInputs]
          simp [values,args]
        simp only [Plan.saved,plan,IOFactoryRows.apply_pack]
        rw [inputs]
        apply both_calls cb.property
        · simp [values,sizes.2.1]
        · intro dispatch
          exact FileWrite.readWrite_sound w.property (FileWrite.slotMap_ok _ _ _) dispatch⟩
  else none

def ruleType (m : IOFront.Module) (names : List String) (internal : String) : Option LF.Term :=
  match names.find? (fun f => FileWrite.proofKey f == internal) with
  | some f => (derive m f).map fun w => FileWrite.claim f w.path w.text
  | none => do
    let f ← names.find? (fun f => FileWrite.identityKey f == internal)
    let _ ← interface m f
    return .family "WriteTarget"

theorem ruleType_sound {m names internal f path text}
    (accepted : ruleType m names internal = some (FileWrite.claim f path text)) :
    f ∈ names ∧ ∃ p, Behavior m f path text p := by
  unfold ruleType at accepted
  cases h : names.find? (fun n => FileWrite.proofKey n == internal) with
  | some n =>
    cases hd : derive m n with
    | none => simp [h,hd] at accepted
    | some w =>
      have eq := FileWrite.claim_inj (by simpa [h,hd] using accepted)
      obtain ⟨rfl,rfl,rfl⟩ := eq
      exact ⟨List.mem_of_find?_eq_some h,w.plan,w.sound⟩
  | none =>
    cases hi : names.find? (fun n => FileWrite.identityKey n == internal) with
    | none => simp [h,hi] at accepted
    | some n => cases hp : interface m n <;> simp [h,hi,hp,FileWrite.claim] at accepted

def session (make call : Dispatch) (f : String) (xs ys : List String) : Tree Val :=
  (make f (xs.map Val.str)).bind fun cb => applyFn call cb (ys.map Val.str)

/-- The same host handles both stages, including a failure at the optional
creation log or a failure during the write. Each stage may run at its own
recursion depth. -/
theorem session_exact (b : Behavior m f path text p) (depth callDepth : Nat) (xs ys : List String)
    (hx : xs.length = p.factoryArity) (hy : ys.length = p.callbackArity) :
    let args := fromArgs (xs ++ ys)
    let expected := afterLog p.log (WriteContract.written p.site
      (FileWrite.Text.eval args path) (FileWrite.Text.eval args text))
    let prog := IOArtifact.program m
    session (IOCEK.invoke prog (depth+1)) (IOCEK.invoke prog (callDepth+1)) f xs ys = expected ∧
    session (native (compileProgram prog) (depth+1)) (native (compileProgram prog) (callDepth+1))
      f xs ys = expected := by
  dsimp only [session]
  obtain ⟨ci,cc⟩ := b.create depth xs hx
  obtain ⟨wi,wc⟩ := b.invoke callDepth xs ys hx hy
  rw [ci,cc]
  cases h : p.log with
  | none => simp [afterLog,wi,wc]
  | some log => rcases log with ⟨site,msg⟩; simp [afterLog,Tree.bind_ask,wi,wc]

/-- Granted, fault-free execution changes precisely the file selected by the
contract, whether the factory constructs its callback silently or logs first. -/
theorem restricted_allowed (b : Behavior m f path text p) (depth callDepth : Nat) (xs ys : List String)
    (hx : xs.length = p.factoryArity) (hy : ys.length = p.callbackArity)
    (g : RestrictedIO.Grants) (w : World)
    (granted : g.write (FileWrite.Text.eval (fromArgs (xs ++ ys)) path) = true)
    (logged : p.log.isSome = true → g.stderr = true) (noFault : w.schedule = []) :
    let prog := IOArtifact.program m
    let i := observe (RestrictedIO.handler g)
      (session (IOCEK.invoke prog (depth+1)) (IOCEK.invoke prog (callDepth+1)) f xs ys) w
    let c := observe (RestrictedIO.handler g)
      (session (native (compileProgram prog) (depth+1)) (native (compileProgram prog) (callDepth+1))
        f xs ys) w
    let args := fromArgs (xs ++ ys)
    c = i ∧ i.result = some (.ok .unit) ∧
      i.state.files = store w.files (FileWrite.Text.eval args path) (bytes (FileWrite.Text.eval args text)) := by
  dsimp only
  obtain ⟨hi,hc⟩ := session_exact b depth callDepth xs ys hx hy
  rw [hi,hc]
  cases log : p.log with
  | none =>
    simp [afterLog,WriteContract.written,observe,RestrictedIO.handler,RestrictedIO.dispatch,
      granted,noFault,deviceWrite]
  | some l =>
    rcases l with ⟨site,msg⟩
    have allowLog := logged (by simp [log])
    simp [afterLog,WriteContract.written,observe,RestrictedIO.handler,RestrictedIO.dispatch,
      allowLog,granted,noFault,deviceWrite,respond,service]

def writerRule (m : IOFront.Module) (names : List String) (key : String) : Option LF.Term :=
  FileWrite.ruleType m names key <|> ruleType m names key

def WritesFile (m : IOFront.Module) (f : String) (path text : FileWrite.Text) : Prop :=
  FileWrite.Writes m f path text ∨ ∃ p, Behavior m f path text p

theorem writerRule_sound {m names internal f path text}
    (accepted : writerRule m names internal = some (FileWrite.claim f path text)) :
    f ∈ names ∧ WritesFile m f path text := by
  cases h : FileWrite.ruleType m names internal with
  | none =>
    obtain ⟨mem,ok⟩ := ruleType_sound (by simpa [writerRule,h] using accepted)
    exact ⟨mem,Or.inr ok⟩
  | some ty =>
    have ht : ty = FileWrite.claim f path text := by simpa [writerRule,h] using accepted
    obtain ⟨mem,ok⟩ := FileWrite.ruleType_sound (h.trans (congrArg some ht))
    exact ⟨mem,Or.inl ok⟩

/-- Composed LF terms may reuse earlier proved contracts. The meaning of earlier
declarations is supplied by the LF model; writerRule_sound checks the concrete
source reflection rule independently of that model. -/
theorem checked_claim (m : IOFront.Module) (wordRun : LF.Semantics.Observation)
    (model : LF.Semantics.Model sig wordRun)
    (meaning : ∀ f path text t, model.member (FileWrite.claim f path text) t ↔ WritesFile m f path text)
    (replay : ∀ f n k y, sig.replay f n k = some y → wordRun f n y)
    (accepted : (LF.check sig fuel [] proof (FileWrite.claim f path text)).isSome) :
    WritesFile m f path text := by
  obtain ⟨t, typed⟩ := LF.certificate_sound accepted
  apply (meaning f path text t).mp
  simpa only [LF.Semantics.subst_id] using
    (LF.Semantics.fundamental model replay typed (LF.Semantics.fits_empty model.toProducts LF.Term.var))

#print axioms ruleType_sound
#print axioms session_exact
#print axioms restricted_allowed
#print axioms writerRule_sound
end Risp.FileWriteFactory
