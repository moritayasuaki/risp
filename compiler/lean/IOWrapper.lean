import IOFront
import IORows
import IOObservations
import IOCEK
import HostEffects

/-! Command-line finalization after an ordinary (non-traced) call. Return bytes
and diagnostics each use a `write_all` plus a flush. The final sink may commit a
prefix and then fail independently of the program's preceding host requests. -/
namespace Risp.IOWrapper
open IOCompiler IOCompiler.Observation HostEffects

/-- Used by both the executable model and the complete Rust artifact renderer. -/
def suppress (m : IOFront.Module) (name : String) : Bool :=
  (m.find? (·.name == name)).any (fun f => f.result == .unit && !(IORows.infer m.decls name).isEmpty)

private def stringsText (xs : List String) : String :=
  "(list" ++ String.join (xs.map fun s => " (string " ++ Strings.encode s ++ ")") ++ ")"

private def digits := "0123456789abcdef".toList

def bytesText (xs : List UInt8) : String :=
  "(bytes \"" ++ String.ofList (xs.flatMap fun b =>
    [digits[b.toNat / 16]!, digits[b.toNat % 16]!]) ++ "\")"

def wordsText (xs : List UInt32) : String :=
  "(list" ++ String.join (xs.map fun w => s!" (word {w.toNat})") ++ ")"

def signedText (n : Int64) : String :=
  "(i64 " ++ (if n.toInt < 0 then "" else "+") ++ toString n.toInt ++ ")"

def envText (xs : List (String × String)) : String :=
  "(map" ++ String.join (xs.map fun (k,v) =>
    " ((string " ++ Strings.encode k ++ ") (string " ++ Strings.encode v ++ "))") ++ ")"

def commandsText (xs : List (List String)) : String :=
  "(list" ++ String.join (xs.map fun cmd => " " ++ stringsText cmd) ++ ")"

/-- Portable values can cross the invocation boundary. Function pointers can
travel between Risp functions, including inside pairs. -/
def portable : Val → Option String
  | .unit => some "unit"
  | .strings xs => some (stringsText xs)
  | .words xs => some (wordsText xs)
  | .signed n => some (signedText n)
  | .envMap xs => some (envText xs)
  | .commands xs => some (commandsText xs)
  | .bytes xs => some (bytesText xs)
  | .str s => some ("(string " ++ Strings.encode s ++ ")")
  | .word n => some (s!"(word {n.toNat})")
  | .boolean b => some (if b then "(boolean #t)" else "(boolean #f)")
  | .pair a b => do return "(pair " ++ (← portable a) ++ " " ++ (← portable b) ++ ")"
  | .fnVal _ | .closed .. => none

/-- The emitted `Host::write_host` writes structural delimiters and each pair
field in sequence. Only portable result types have a generated wrapper. -/
def writeHost : Val → Option Bytes
  | .unit => some (bytes "unit")
  | .strings xs => some (bytes (stringsText xs))
  | .words xs => some (bytes (wordsText xs))
  | .signed n => some (bytes (signedText n))
  | .envMap xs => some (bytes (envText xs))
  | .commands xs => some (bytes (commandsText xs))
  | .bytes xs => some (bytes (bytesText xs))
  | .str s => some (bytes "(string " ++ bytes (Strings.encode s) ++ bytes ")")
  | .word n => some (bytes s!"(word {n.toNat})")
  | .boolean b => some (bytes (if b then "(boolean #t)" else "(boolean #f)"))
  | .pair a b => do return bytes "(pair " ++ (← writeHost a) ++ bytes " " ++ (← writeHost b) ++ bytes ")"
  | .fnVal _ | .closed .. => none

private theorem bytes_append (x y : String) : bytes (x ++ y) = bytes x ++ bytes y := by
  change (x.toUTF8 ++ y.toUTF8).data.toList = _
  simp [bytes]

theorem writeHost_portable (v : Val) : writeHost v = (portable v).map bytes := by
  induction v with
  | word | unit | strings | bytes | words | commands | signed | envMap | boolean | fnVal | closed => rfl
  | str s => simp [writeHost, portable, bytes_append]
  | pair a b left right =>
    cases ha : portable a <;> cases hb : portable b <;>
      simp [writeHost, portable, left, right, ha, hb, bytes_append]

structure CLI where
  /-- `none` denotes a finite unfolding that has not reached a process exit. -/
  exit : Option Nat
  world : World

inductive Stream where
  | stdout | stderr

/-- A single `write_all` and flush on the indicated stream. The result and state
are separate so a failing writer may commit any prefix, including the whole line. -/
abbrev Sink := Stream → Bytes → World → Except String Unit × World

def successfulSink : Sink
  | .stdout, data, w => (.ok (),{w with stdout := w.stdout ++ data})
  | .stderr, data, w => (.ok (),{w with stderr := w.stderr ++ data})

def finishError (sink : Sink) (error : String) (w : World) : CLI :=
  -- A diagnostic-write failure does not recursively emit another diagnostic.
  ⟨some 1, (sink .stderr (lineBytes error) w).2⟩

def finishWith (serialize : Val → Option Bytes) (sink : Sink) (silent : Bool) (r : Report Val World) : CLI :=
  match r.result with
  | none => ⟨none,r.state⟩
  | some (.error e) => finishError sink e r.state
  | some (.ok v) =>
    if silent then ⟨some 0,r.state⟩ else
      match serialize v with
      | none => finishError sink "InterfaceError: nonportable return value" r.state
      | some line =>
        match sink .stdout (line ++ [10]) r.state with
        | (.ok (),w) => ⟨some 0,w⟩
        | (.error msg,w) => finishError sink ("HostError: writing return value: " ++ msg) w

abbrev interpreterFinishWith := finishWith (fun v => (portable v).map bytes)
abbrev nativeFinishWith := finishWith writeHost
abbrev interpreterFinish := interpreterFinishWith successfulSink
abbrev nativeFinish := nativeFinishWith successfulSink

theorem finish_eq (sink : Sink) (silent : Bool) (r : Report Val World) :
    nativeFinishWith sink silent r = interpreterFinishWith sink silent r := by
  simp only [nativeFinishWith, interpreterFinishWith, funext writeHost_portable]

/-- If writing the return fails, the error report starts from that writer's
post-failure state; a subsequent diagnostic-write failure preserves its own state. -/
theorem return_error {sink : Sink} {r : Report Val World} {v : Val} {msg : String} {partialState : World}
    (returned : r.result = some (.ok v))
    (encoded : writeHost v = some line)
    (writeFailed : sink .stdout (line ++ [10]) r.state = (.error msg, partialState)) :
    nativeFinishWith sink false r = finishError sink ("HostError: writing return value: " ++ msg) partialState := by
  simp [nativeFinishWith, finishWith, returned, encoded, writeFailed]

/-- For every host operating on a concrete byte world, compare final exit
status, stdout, stderr, every file, remaining input, and pending signals. -/
theorem cli_equiv_with (m : IOFront.Module) (name : String) (args : List Val) (depth : Nat)
    (h : IOEffects.Handler World) (w : World) (sink : Sink) :
    let p : Program := fun n => m.decls.lookup n
    nativeFinishWith sink (suppress m name) (observe h (native (compileProgram p) depth name args) w) =
      interpreterFinishWith sink (suppress m name) (observe h (IOCEK.invoke p depth name args) w) := by
  simp only [native_eq_source, IOCEK.invoke_eq_source, finish_eq]

theorem cli_equiv (m : IOFront.Module) (name : String) (args : List Val) (depth : Nat)
    (h : IOEffects.Handler World) (w : World) :
    let p : Program := fun n => m.decls.lookup n
    nativeFinish (suppress m name) (observe h (native (compileProgram p) depth name args) w) =
      interpreterFinish (suppress m name) (observe h (IOCEK.invoke p depth name args) w) :=
  cli_equiv_with m name args depth h w successfulSink

end Risp.IOWrapper
