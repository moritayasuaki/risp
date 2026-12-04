import IOFront
import HostEffects
import IOCEK
import IOPolyRows

namespace Risp.CallbackIO
open IOCompiler IOEffects HostEffects

private def save : Decl := ⟨[0], .host .writeFile 99
  (.cons (.lit (.str "saved.txt")) (.cons (.place 0 []) .nil))⟩
private def emit : Decl := ⟨[0], .host .print 250 (.cons (.place 0 []) .nil)⟩
private def fnType := "fn(String, &mut dyn HostIo) -> std::io::Result<()>"
private def destination : Decl := ⟨[0], .branch (.place 0 [])
  (.fnVal "save" fnType) (.fnVal "#lambda1" fnType)⟩
private def sendLine : Decl := ⟨[0], .invoke (.place 0 []) (.cons (.host .readLine 333 .nil) .nil)⟩
private def route : Decl := ⟨[0], .call "send-line"
  (.cons (.call "destination" (.cons (.place 0 []) .nil)) .nil)⟩
private def routeOnSignal : Decl := ⟨[], .call "route" (.cons (.host .signalPending 463 .nil) .nil)⟩
private def definitions : List (String × Decl) :=
  [("save", save), ("#lambda1", emit), ("destination", destination),
   ("send-line", sendLine), ("route", route), ("route-on-signal", routeOnSignal)]

/-- Source bytes consumed by both the ordinary reader and artifact checker. -/
def sourceText := include_str "callback-io.risp"

@[irreducible] def sourceDecls : List (String × Decl) :=
  (IOFront.prepare sourceText.toUTF8).toOption.map (·.decls) |>.getD []

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
set_option cbv.maxSteps 2000000 in
private theorem checked_decls : sourceDecls = definitions := by
  unfold sourceDecls IOFront.prepare
  rw [IOReader.read_toUTF8]
  cbv

def program : Program := fun n => sourceDecls.lookup n

/-- After a successful read, the helper applies the supplied callback to that line.
    The callback may be returned from another function or supplied by a caller. -/
theorem send_line (f : String) (depth : Nat) :
    source program (depth+1) "send-line" [.fnVal f] =
      .ask .readLine (fun (text : String) => source program depth f [.str text]) (some 333) := by
  unfold program
  rw [checked_decls]
  rfl

/-- The callback's contract may be any row. Reading can fail before the
    callback runs; a successful read passes its exact text to that callback. -/
theorem send_line_contract (f : String) (depth : Nat) (row : IORows.Row)
    (callback : ∀ text, IORows.Within row (source program depth f [.str text])) :
    let bound := Effect.readLine :: row
    IORows.Within bound (IOCEK.invoke program (depth + 1) "send-line" [.fnVal f]) ∧
    IORows.Within bound (native (compileProgram program) (depth + 1) "send-line" [.fnVal f]) := by
  simp only [IOCEK.invoke_eq_source, native_eq_source, and_self, send_line]
  exact ⟨List.mem_cons_self, fun text =>
    IORows.widen (fun _ h => List.mem_cons_of_mem _ h) (fun _ h => h) _ (callback text)⟩

/-- The first poll chooses the destination. Reading precedes the write in both arms. -/
def routeTree : Tree Val :=
  .ask .signalPending (fun (pending : Bool) =>
    .ask .readLine (fun (text : String) =>
      if pending then .ask (.writeFile "saved.txt" text) (fun _ => .done .unit) (some 99)
      else .ask (.print text) (fun _ => .done .unit) (some 250)) (some 333)) (some 463)

theorem route_tree (depth : Nat) :
    source program (depth+4) "route-on-signal" [] = routeTree := by
  unfold program
  rw [checked_decls]
  apply congrArg (fun k => Tree.ask .signalPending k (some 463))
  funext pending
  cases pending <;> rfl

def delivered (b : Bool) (s : String) : Request :=
  if b then .writeFile "saved.txt" s else .print s

/-- Successful delivery consumes the pending signal and one input line. When
    the poll succeeds, either the whole file is replaced or one stdout line is
    appended. Every other file and stderr retain their previous contents. -/
def afterRoute (w : World) (picked : Bool) (s : String) (rest : Bytes) : World :=
  { w with
    stdin := rest, pending := false, schedule := [],
    files := if picked then store w.files "saved.txt" (bytes s) else w.files,
    filePaths := if picked then "saved.txt" :: w.filePaths else w.filePaths,
    fileInfoReply := if picked then (deviceWrite w.toDevices "saved.txt" (bytes s)).fileInfoReply else w.fileInfoReply,
    stdout := if picked then w.stdout else w.stdout ++ lineBytes s,
    requests := w.requests ++ [.signalPending, .readLine, delivered picked s] }

theorem route_run (w : World) (signal : Bool) (s : String) (rest : Bytes)
    (enabled : w.signalsEnabled = true) (input : nextInput w.stdin = (.ok (some s), rest))
    (ticks : w.schedule = [⟨signal, none⟩])
    (destination : (w.pending || signal) = true → writable w.toDevices "saved.txt" = true) :
    run handle routeTree w = (.ok .unit, afterRoute w (w.pending || signal) s rest) := by
  have path : canonical "saved.txt" = "saved.txt" := by cbv
  cases h : w.pending || signal with
  | false =>
    simp [run, routeTree, handle, respond, service, afterRoute, delivered, enabled, input,
      ticks, h, Except.bind, Option.elim, List.append_assoc]
  | true =>
    have permitted := destination h
    simp [run, routeTree, handle, respond, service, afterRoute, delivered, enabled, input,
      ticks, h, Except.bind, Option.elim, List.append_assoc]
    simp [writable] at permitted
    simp [writable, permitted, path, deviceWrite] <;> rfl

/-- The checked source and its compiled translation have these effects for every
    successful input line, every initial output and file image, and either signal reply. -/
theorem engines_route (depth : Nat) (w : World) (signal : Bool) (s : String) (rest : Bytes)
    (enabled : w.signalsEnabled = true) (input : nextInput w.stdin = (.ok (some s), rest))
    (ticks : w.schedule = [⟨signal, none⟩])
    (destination : (w.pending || signal) = true → writable w.toDevices "saved.txt" = true) :
    let result := (Except.ok Val.unit, afterRoute w (w.pending || signal) s rest)
    run handle (IOCEK.invoke program (depth+4) "route-on-signal" []) w = result ∧
    run handle (native (compileProgram program) (depth+4) "route-on-signal" []) w = result := by
  simp only [IOCEK.invoke_eq_source, native_eq_source, route_tree,
             route_run w signal s rest enabled input ticks destination, and_self]

set_option maxRecDepth 50000 in
/-- Choosing a pointer is pure. Invoking it may print or replace a file.
    Only the outer entry polls, so its row additionally includes signalPending. -/
theorem inferred_rows :
    IORows.infer sourceDecls "destination" = [] ∧
    IORows.infer sourceDecls "send-line" = [.print, .readLine, .writeFile] ∧
    IORows.infer sourceDecls "route-on-signal" = [.print, .readLine, .writeFile, .signalPending] := by
  rw [checked_decls]
  decide +kernel

set_option maxRecDepth 50000 in
/-- In the signal-driven example, the split between selecting and invoking a
callback is visible in their separate inferred schemes. -/
theorem callback_scheme :
    (IOPolyRows.infer sourceDecls "destination").run = [] ∧
    (IOPolyRows.infer sourceDecls "send-line").run = [.op .readLine, .param 0] := by
  rw [checked_decls]
  decide +kernel

/-- The smaller example uses the same helper at two independent call sites. -/
def callSiteSource := include_str "callback-rows.risp"

@[irreducible] def callSiteDecls : List (String × Decl) :=
  (IOFront.prepare callSiteSource.toUTF8).toOption.map (·.decls) |>.getD []

private def sendTo (target : String) : Decl :=
  ⟨[], .call "send-line" (.cons (.fnVal target fnType) .nil)⟩

private def callSiteDefinitions : List (String × Decl) := [
  ("send-line", ⟨[0], .invoke (.place 0 []) (.cons (.host .readLine 66 .nil) .nil)⟩),
  ("display", ⟨[0], .host .print 115 (.cons (.place 0 []) .nil)⟩),
  ("save", ⟨[0], .host .writeFile 157 (.cons (.lit (.str "saved.txt")) (.cons (.place 0 []) .nil))⟩),
  ("send-stdout", sendTo "display"), ("send-file", sendTo "save")]

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
set_option cbv.maxSteps 2000000 in
private theorem checked_call_sites : callSiteDecls = callSiteDefinitions := by
  unfold callSiteDecls IOFront.prepare
  rw [IOReader.read_toUTF8]
  cbv

set_option maxRecDepth 50000 in
/-- Solving the exact distributed source substitutes the printer's row at one
call and the file writer's row at the other. -/
theorem polymorphic_rows :
    (IOPolyRows.infer callSiteDecls "send-line").run = [.op .readLine, .param 0] ∧
    (IOPolyRows.infer callSiteDecls "send-stdout").run = [.op .print, .op .readLine] ∧
    (IOPolyRows.infer callSiteDecls "send-file").run = [.op .readLine, .op .writeFile] := by
  rw [checked_call_sites]
  decide +kernel

end Risp.CallbackIO
