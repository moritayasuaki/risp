import ContFront
import HostEffects

/-! Execute the distributed higher-order program in both proved semantics.
Compare the actual resumptions, their arguments, and the host state with the
success, early EOF and partial-write cases exercised by the executable tests. -/
open Risp Risp.ContLinear Risp.IOCompiler Risp.HostEffects

private inductive Seen where
  | create (id : Nat)
  | resume (id : Nat) (argument : Val)
  | io (request : IOEffects.Request)
  deriving Repr, DecidableEq

private def seen : Event → Seen
  | .create id _ => .create id
  | .resume id _ arg => .resume id arg
  | .host q _ _ => .io q

private def checkRun (m : ContLinear.Module) (eof partialWrite : Bool) : IO Unit := do
  let path := if partialWrite then "damaged" else "saved"
  let world : World := {
    stdin := if eof then lineBytes "hello" else bytes "hello\nsaved text\n"
    schedule := if partialWrite then List.replicate 4 {} ++ [⟨false,some (.writePrefix 2 "disk full")⟩] else []
  }
  let prefixEvents : List Seen := [
    .create 0, .io (.eprint "opening"), .io .readLine, .create 1, .resume 1 (.str "hello"),
    .io (.print "> hello"), .io .readLine]
  let expected := if eof then prefixEvents else prefixEvents ++ [
    .create 2, .resume 2 (.str "saved text"), .resume 0 (.str "> saved text"),
    .io (.writeFile path "> saved text")]
  let file := if eof then none else some (bytes (if partialWrite then "> " else "> saved text"))
  for run in [interpreted, compiled] do
    for depth in [0:8] do
      let prefixReport := report handle (run m depth "main" [.str path]) world
      unless (prefixReport.events.map seen).isPrefixOf expected do
        throw <| IO.userError s!"indirect-call prefix differs at depth {depth}"
    let r := report handle (run m 16 "main" [.str path]) world
    let trace := r.events.map seen
    unless trace == expected do throw <| IO.userError s!"unexpected control/I/O order {repr trace}"
    let outcomeOK := match r.result with
      | some (.ok .unit) => !eof && !partialWrite
      | some (.error _) => eof || partialWrite
      | _ => false
    unless outcomeOK && r.state.stdout == lineBytes "> hello" && r.state.stderr == lineBytes "opening"
        && r.state.files path == file do
      throw <| IO.userError s!"unexpected result or host state for eof={eof}, partialWrite={partialWrite}"

private def checkFactorySession : IO Unit := do
  -- Creation resumes with a function value. Invoking it starts a new CPS
  -- call, whose ID must follow the one already spent during creation.
  let source := "(def deliver () ((k (Cont Unit Unit))) Unit (resume k (print \"inner\"))) " ++
    "(def inner () () Unit (deliver (cont ((v Unit)) Unit v))) " ++
    "(def select () ((k (Cont (Fn () Unit) (Fn () Unit)))) (Fn () Unit) (resume k (fn-val inner))) " ++
    "(def factory () () (Fn () Unit) (select (cont ((f (Fn () Unit))) (Fn () Unit) f)))"
  let .ok m := ContFront.prepare source.toUTF8 | throw <| IO.userError "factory failed preparation"
  let expected : List Seen := [.create 0, .resume 0 (.fnVal "inner"), .create 1,
    .io (.print "inner"), .resume 1 .unit]
  let interp := thenDo (interpreted m 8 "factory" []) (fun f => interpretedCallback m 8 f [])
  let native := thenDo (compiled m 8 "factory" []) (fun f => compiledCallback m 8 f [])
  for tree in [interp, native] do
    let r := report handle tree {}
    unless r.events.map seen == expected && r.state.stdout == lineBytes "inner" do
      throw <| IO.userError "factory and invocation did not share the expected control and I/O trace"
    let some (.ok .unit) := r.result | throw <| IO.userError "factory or returned callback failed"

private inductive ForwardFault where
  | none | read | partialWrite
  deriving DecidableEq, Repr

private def checkForward (m : ContLinear.Module) (signal : Bool) (fault : ForwardFault) : IO Unit := do
  let text := if signal then "from file" else "from stdin"
  let input := lineBytes "from stdin"
  let world : World := {
    stdin := input
    files := fun p => if p == "source" then some (bytes "from file") else none
    signalsEnabled := true
    schedule := [⟨signal, none⟩,
      ⟨false, if fault == .read then some (.before "read failed") else none⟩,
      ⟨false, if fault == .partialWrite then some (.writePrefix 2 "disk full") else none⟩]
  }
  let read := if signal then IOEffects.Request.readFile "source" else .readLine
  let beforeResume : List Seen := [.create 0, .io (.attempt .signalPending), .io read]
  let expected := if fault == .read then beforeResume else
    beforeResume ++ [.resume 0 (.str text), .io (.writeFile "output" text)]
  let outputFile := match fault with
    | .none => some (bytes text)
    | .partialWrite => some ((bytes text).take 2)
    | .read => none
  for run in [interpreted, compiled] do
    let invokeMain := fun depth => report handle (run m depth "main" [.str "source", .str "output"]) world
    for depth in [0:8] do
      unless ((invokeMain depth).events.map seen).isPrefixOf expected do
        throw <| IO.userError s!"forward changed the trace prefix at depth {depth}"
    let r := invokeMain 16
    let ok := match r.result with
      | some (.ok .unit) => fault == .none
      | some (.error _) => fault != .none
      | _ => false
    unless ok && r.events.map seen == expected && r.nextId == 1 && !r.state.pending &&
        r.state.files "source" == world.files "source" && r.state.files "output" == outputFile &&
        r.state.stdin == (if signal || fault == .read then input else []) &&
        r.state.stdout.isEmpty && r.state.stderr.isEmpty do
      throw <| IO.userError s!"unexpected forward trace for signal={signal}, fault={repr fault}: {repr (r.events.map seen)}"

private def checkForwardChain : IO Unit := do
  let source ← IO.FS.readBinFile "conformance/continuation-chain.risp"
  let .ok m := ContFront.prepare source | throw <| IO.userError "forward chain failed preparation"
  let expected : List Seen := [.io (.eprint "select"), .io .readLine, .create 0,
    .io (.eprint "callee"), .io (.eprint "operand"), .create 1, .resume 1 (.str "line"),
    .resume 0 (.str "line"), .io (.print "line")]
  for run in [interpreted, compiled] do
    let r := report handle (run m 16 "main" []) {stdin := lineBytes "line"}
    let some (.ok .unit) := r.result | throw <| IO.userError "forward chain did not complete"
    unless r.events.map seen == expected && r.nextId == 2 && r.state.stdout == lineBytes "line" do
      throw <| IO.userError s!"unexpected forwarding order {repr (r.events.map seen)}"

private def checkPolymorphic : IO Unit := do
  let source ← IO.FS.readBinFile "examples/polymorphic-cps.risp"
  let .ok m := ContFront.prepare source | throw <| IO.userError "polymorphic relay failed preparation"
  for signal in [false, true] do
    for fault in [ForwardFault.none, .read, .partialWrite] do
      let text := if signal then "from file" else "from stdin"
      let world : World := {
        stdin := lineBytes "from stdin", signalsEnabled := true
        files := fun p => if p == "source" then some (bytes "from file") else none
        schedule := [⟨signal, none⟩,
          ⟨false, if fault == .read then some (.before "read failed") else none⟩,
          ⟨false, if fault == .partialWrite then some (.writePrefix 2 "disk full") else none⟩]
      }
      let read := if signal then IOEffects.Request.readFile "source" else .readLine
      let beforeRead : List Seen := [.io (.attempt .signalPending), .create 0, .io read]
      let beforeWrite := [.resume 0 (.str text), .io (.writeFile "dest" text)]
      let summary : List Seen := [.create 1, .resume 1 (.word 1), .io (.print "saved: 1")]
      let (expected, file) := match fault with
        | .read => (beforeRead, none)
        | .partialWrite => (beforeRead ++ beforeWrite, some ((bytes text).take 2))
        | .none => (beforeRead ++ beforeWrite ++ summary, some (bytes text))
      for run in [interpreted, compiled] do
        let r := report handle (run m 12 "main" [.str "source", .str "dest"]) world
        let ok := match r.result with
          | some (.ok .unit) => fault == .none
          | some (.error _) => fault != .none
          | _ => false
        unless ok && r.events.map seen == expected && r.state.files "dest" == file &&
            r.state.stdout == (if fault == .none then lineBytes "saved: 1" else []) do
          throw <| IO.userError s!"polymorphic relay trace differs for signal={signal}, fault={repr fault}"

private def checkRecursiveForward : IO Unit := do
  let mono := "(def again () ((k (Cont Unit Unit))) Unit (begin (eprint \"step\") (invoke (fn-val again) k))) " ++
    "(def main () () Unit (invoke (fn-val again) (cont ((x Unit)) Unit x)))"
  let poly := "(def again ((A) (R)) ((k (Cont A R))) R (begin (eprint \"step\") (invoke (fn-val again A R) k))) " ++
    "(def main () () U32 (invoke (fn-val again String U32) (cont ((x String)) U32 (begin (print x) 1))))"
  for source in [mono, poly] do
    let .ok m := ContFront.prepare source.toUTF8 | throw <| IO.userError "recursive forward failed preparation"
    for run in [interpreted, compiled] do
      for depth in [1:12] do
        let r := report handle (run m depth "main" []) {}
        let expected := Seen.create 0 :: List.replicate (depth - 1) (.io (.eprint "step"))
        unless r.result.isNone && r.events.map seen == expected && r.nextId == 1 do
          throw <| IO.userError s!"unexpected recursion prefix at depth {depth}: {repr (r.events.map seen)}"

def main : IO Unit := do
  let source ← IO.FS.readBinFile "examples/continuation-callbacks.risp"
  let .ok m := ContFront.prepare source | throw <| IO.userError "higher-order example failed preparation"
  checkRun m false false
  checkRun m true false
  checkRun m false true
  checkFactorySession
  let forward ← IO.FS.readBinFile "examples/continuation-forward.risp"
  let .ok m := ContFront.prepare forward | throw <| IO.userError "forward example failed preparation"
  for signal in [false, true] do
    for fault in [ForwardFault.none, .read, .partialWrite] do checkForward m signal fault
  checkForwardChain
  checkRecursiveForward
  checkPolymorphic
  IO.println "Both control models matched the callback, forwarding and polymorphic examples' resumptions, I/O order and file bytes."
