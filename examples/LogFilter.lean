import IOExamples
import IOFront
import IOCEK
import IOFactoryRows

/-! The source-linked log filter is specified by its entire request tree. Each
line reply determines the next request, including the terminal count on stderr. -/
namespace Risp.LogFilter

open IOCompiler IOEffects IORows IOFactoryRows

def sourceText := include_str "log-filter.risp"

private def one (a : Expr) := Args.cons a .nil
private def two (a b : Expr) := Args.cons a (one b)
private def count := Expr.place 0 []
private def line := Expr.place 1 [1]
private def inc := Expr.scalar .add (two count (.lit (.word 1)))
private def scanDecl : Decl := ⟨[0],
  .block (.bind 1 "(bool, String)" (.host .nextLine 70 .nil)
    (.branch (.place 1 [0])
      (.branch (.scalar .contains (two line (.lit (.str "ERROR"))))
        (.block (.dropThen (.host .print 193 (one line)) (.call "scan" (one inc))))
        (.call "scan" (one count)))
      (.host .eprint 282 (one (.scalar .formatWord (one count))))))⟩
private def mainDecl : Decl := ⟨[], .call "scan" (one (.lit (.word 0)))⟩
private def definitions : Decls := [("scan",scanDecl),("main",mainDecl)]

@[irreducible] def image : Option (Nat × Decls) :=
  (IOFront.prepare sourceText.toUTF8).toOption.map (fun m => (m.callbackDepth,m.decls))

set_option maxRecDepth 50000 in
set_option maxHeartbeats 4000000 in
set_option cbv.maxSteps 4000000 in
private theorem checked : image = some (1,definitions) := by
  unfold image IOFront.prepare
  rw [IOReader.read_toUTF8]
  cbv

def program : Program := fun n => image.bind (fun m => m.2.lookup n)

def row (name : String) : Option Scheme :=
  image.map fun (cap,ds) => IOFactoryRows.infer cap ds name 0

set_option maxRecDepth 50000 in
/-- Exactly the line reader and the two output streams are needed. -/
theorem inferred_rows :
    row "scan" = some [.op .print,.op .eprint,.op .nextLine] ∧
    row "main" = some [.op .print,.op .eprint,.op .nextLine] := by
  simp only [row, checked, Option.map_some]
  decide +kernel

private def next (recur : UInt32 → Tree Val) (n : UInt32) : Reply .nextLine → Tree Val
  | (false,_) => .ask (.eprint (toString n.toNat)) (fun _ => .done .unit) (some 282)
  | (true,s) =>
    if s.contains "ERROR" then .ask (.print s) (fun _ => recur (n+1)) (some 193)
    else recur n

/-- At each call-depth bound this tree specifies all possible replies from the
host. Matching lines are printed before the recursive read. The count wraps at
2^32, in agreement with Risp's U32 addition. -/
def requests : Nat → UInt32 → Tree Val
  | 0,_ => .cutoff
  | depth+1,n => .ask .nextLine (next (requests depth) n) (some 70)

private theorem scan_step (depth : Nat) (n : UInt32) :
    source program (depth+1) "scan" [.word n] =
    .ask .nextLine (next (fun m => source program depth "scan" [.word m]) n) (some 70) := by
  have entry : program "scan" = some scanDecl := by rw [program, checked]; rfl
  simp only [source, entry]
  apply congrArg (fun k => Tree.ask .nextLine k (some 70))
  funext reply
  rcases reply with ⟨has,text⟩
  cases has with
  | false => rfl
  | true =>
    cases h : text.contains "ERROR" <;>
      simp [scanDecl, one, two, line, count, inc, evalExpr, evalArgs, Tree.bind,
        optionalText, lookup, project, choose, evalScalar, scalarResult, Scalar.val,
        primitive, deliver, List.lookup, h, next] <;> rfl

private theorem scan_requests (depth : Nat) (n : UInt32) :
    source program depth "scan" [.word n] = requests depth n := by
  induction depth generalizing n with
  | zero => rfl
  | succ d ih =>
    rw [scan_step, requests]
    rw [show (fun m => source program d "scan" [.word m]) = requests d from funext ih]

/-- Both evaluators take exactly this sequence of reads, conditional stdout
writes and final stderr count, for every starting count and call-depth bound. -/
theorem scan_behavior (depth : Nat) (n : UInt32) :
    IOCEK.invoke program depth "scan" [.word n] = requests depth n ∧
    native (compileProgram program) depth "scan" [.word n] = requests depth n := by
  rw [IOCEK.invoke_eq_source, native_eq_source, scan_requests]
  exact ⟨rfl,rfl⟩

/-- The public script starts at zero and has the same behavior in either engine. -/
theorem main_behavior (depth : Nat) :
    IOCEK.invoke program (depth+1) "main" [] = requests depth 0 ∧
    native (compileProgram program) (depth+1) "main" [] = requests depth 0 := by
  rw [IOCEK.invoke_eq_source, native_eq_source]
  have entry : program "main" = some mainDecl := by rw [program, checked]; rfl
  simp only [source, entry, and_self]
  exact scan_requests depth 0

/-- Starting from the same directory, files, streams and signal schedule,
both engines return the same observation and complete host state. This also
covers host failures and every finite execution prefix. -/
theorem same_observations (depth : Nat) (host : Handler σ) (initial : σ) :
    run host (IOCEK.invoke program (depth+1) "main" []) initial =
    run host (native (compileProgram program) (depth+1) "main" []) initial := by
  rw [(main_behavior depth).1, (main_behavior depth).2]

open HostEffects

def matching (lines : List String) : List String := lines.filter (·.contains "ERROR")

/-- The byte-level result from a successful scan, including the original output
prefixes and filesystem. The line reader consumes through normal EOF. -/
def completed (d : Devices) (lines : List String) (n : UInt32) (result : Except String Val × World) : Prop :=
  result.1 = .ok .unit ∧ result.2.stdin = [] ∧
  result.2.stdout = d.stdout ++ (matching lines).flatMap lineBytes ∧
  result.2.stderr = d.stderr ++ lineBytes (toString (n + UInt32.ofNat (matching lines).length).toNat) ∧
  result.2.files = d.files

private def quietWorld (d : Devices) (ins : Bytes) (qs : List Request) : World :=
  {toDevices := {d with stdin := ins}, requests := qs}

private theorem scan_finite {ins : Bytes} {lines : List String} (h : IOExamples.Reads ins lines)
    (d : Devices) (n : UInt32) (qs : List Request) :
    completed d lines n (run handle (requests (lines.length+1) n) (quietWorld d ins qs)) := by
  induction h generalizing d n qs with
  | eof =>
    simp [completed, matching, requests, next, run, handle, respond, service, quietWorld, nextInput, Except.map, Option.elim]
  | @line ins rest s ss got more ih =>
    by_cases hit : s.contains "ERROR" = true
    · have tail := ih {d with stdout := d.stdout ++ lineBytes s} (n+1) (qs ++ [.nextLine, .print s])
      simpa [completed, matching, requests, quietWorld, run, handle, respond, service, got, next,
        hit, Except.map, Option.elim, List.append_assoc, UInt32.add_assoc, Nat.add_assoc, Nat.add_right_comm, Nat.add_comm] using tail
    · have tail := ih d n (qs ++ [.nextLine])
      simpa [completed, matching, requests, quietWorld, run, handle, respond, service, got, next,
        hit, Except.map, Option.elim] using tail

/-- For every finite successful input, both engines print exactly the matching
lines in order and write their decimal count modulo 2^32 followed by LF to
stderr. Both return Unit and preserve the file contents at every path. -/
theorem all_finite_lines (w : World) (lines : List String) (input : IOExamples.Reads w.stdin lines)
    (quiet : w.schedule = []) :
    completed w.toDevices lines 0 (run handle (IOCEK.invoke program (lines.length+2) "main" []) w) ∧
    completed w.toDevices lines 0 (run handle (native (compileProgram program) (lines.length+2) "main" []) w) := by
  rw [(main_behavior (lines.length+1)).1, (main_behavior (lines.length+1)).2, and_self]
  cases w with
  | mk d ticks qs =>
    change ticks = [] at quiet
    subst ticks
    exact scan_finite input d 0 qs

end Risp.LogFilter
