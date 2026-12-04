import IOFront
import IOCEK
import IOFactoryRows

namespace Risp.FactoryIO
open IOCompiler IOEffects IORows IOFactoryRows

private def callback := IOFront.Ty.fnTy [.str] .unit
private def callbackType := callback.rust .closureHost
private def factoryType := (IOFront.Ty.fnTy [.str] callback).rust .closureHost

private def acquire : Decl := ⟨[0,1], .invoke (.place 0 []) (.cons (.place 1 []) .nil)⟩
private def lifted : Decl := ⟨[0,1], .host .writeFile 236
  (.cons (.place 0 []) (.cons (.place 1 []) .nil))⟩
private def writer : Decl := ⟨[0], .block (.dropThen
  (.host .eprint 179 (.cons (.lit (.str "opening")) .nil))
  (.close "#lambda1" callbackType (.cons (.place 0 []) .nil)))⟩
private def obtainWriter (path : Expr) : Expr := .call "acquire" (.cons (.fnVal "writer" factoryType) (.cons path .nil))
private def defaultPath := Expr.lit (.str "saved.txt")
private def prepareOnly : Decl := ⟨[], .block (.dropThen (obtainWriter defaultPath) (.lit .unit))⟩
private def saveLine : Decl := ⟨[0], .invoke (obtainWriter (.place 0 [])) (.cons (.host .readLine 436 .nil) .nil)⟩
private def runWriter : Decl := ⟨[], .call "save-line" (.cons defaultPath .nil)⟩
private def definitions : Decls :=
  [("acquire", acquire), ("#lambda1", lifted), ("writer", writer),
   ("prepare-only", prepareOnly), ("save-line", saveLine), ("run", runWriter)]

def sourceText := include_str "factory-io.risp"

/-- The artifact checker uses this same source reader, declarations and stage bound. -/
@[irreducible] def image : Option (Nat × Decls) :=
  (IOFront.prepare sourceText.toUTF8).toOption.map (fun m => (m.callbackDepth, m.decls))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
set_option cbv.maxSteps 4000000 in
private theorem checked : image = some (2, definitions) := by
  unfold image IOFront.prepare
  rw [IOReader.read_toUTF8]
  cbv

def program : Program := fun n => image.bind (fun entry => entry.2.lookup n)

def savedWriter (path : String) := packClosure "#lambda1" [.str path]

/-- Constructing the closure logs once. The returned value contains this particular path. -/
theorem creation (path : String) (depth : Nat) :
    let created := Tree.ask (.eprint "opening") (fun _ => .done (savedWriter path)) (some 179)
    IOCEK.invoke program (depth+1) "writer" [.str path] = created ∧
    native (compileProgram program) (depth+1) "writer" [.str path] = created := by
  rw [IOCEK.invoke_eq_source, native_eq_source]
  have entry : program "writer" = some writer := by rw [program, checked]; rfl
  simp only [source, entry, and_self]
  rfl

/-- Invoking the returned value issues precisely one write to its captured path.
The explicit argument supplies the file contents. -/
theorem invocation (path text : String) (depth : Nat) :
    let written := Tree.ask (.writeFile path text) (fun _ => .done Val.unit) (some 236)
    applyFn (IOCEK.invoke program (depth+1)) (savedWriter path) [.str text] = written ∧
    applyFn (native (compileProgram program) (depth+1)) (savedWriter path) [.str text] = written := by
  rw [IOCEK.invoke_eq_source, native_eq_source]
  have entry : program "#lambda1" = some lifted := by rw [program, checked]; rfl
  simp only [savedWriter, packClosure, List.foldl_cons, List.foldl_nil, applyFn, source, entry, and_self]
  rfl

def row (name : String) (stage : Nat) : Option Scheme :=
  image.map fun (cap, ds) => IOFactoryRows.infer cap ds name stage

set_option maxRecDepth 50000 in
/-- Merely invoking the supplied factory uses its stage zero. The returned
callback has the factory argument's independent stage-one row. The path
argument contributes no host effects. -/
theorem acquire_rows :
    row "acquire" 0 = some [.param 0 0] ∧ row "acquire" 1 = some [.param 0 1] := by
  simp only [row, checked, Option.map_some]
  decide +kernel

set_option maxRecDepth 50000 in
/-- Discarding the writer can log opening it. Only invoking it writes a file;
the `run` entry additionally reads its argument. -/
theorem writer_rows :
    row "writer" 0 = some [.op .eprint] ∧ row "writer" 1 = some [.op .writeFile] ∧
    row "prepare-only" 0 = some [.op .eprint] ∧
    row "save-line" 0 = some [.op .eprint, .op .readLine, .op .writeFile] ∧
    row "run" 0 = some [.op .eprint, .op .readLine, .op .writeFile] := by
  simp only [row, checked, Option.map_some]
  decide +kernel

end Risp.FactoryIO
