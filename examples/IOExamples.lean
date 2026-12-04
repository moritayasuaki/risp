import IOFront
import HostEffects

/-! Observable behavior of the checked-in I/O programs. The reader and resolver consume
    the same source bytes as the CLI, including comments and string literals. -/
namespace Risp.IOExamples
open IOCompiler IOEffects HostEffects

def helloSource := include_str "hello-world.risp"
def textSource := include_str "text-io.risp"

@[irreducible] def program (text : String) : Program := fun name =>
  (IOFront.prepare text.toUTF8).toOption.bind (fun m => m.decls.lookup name)

private def helloDecl : Decl := ⟨[], .host .print 24 (.cons (.lit (.str "Hello, world!")) .nil)⟩
private def echoDecl : Decl := ⟨[], .block (.bind 0 "(bool, String)" (.host .nextLine 127 .nil)
  (.branch (.place 0 [0])
    (.block (.dropThen (.host .print 176 (.cons (.place 0 [1]) .nil)) (.call "echo" .nil)))
    (.lit .unit)))⟩

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000
set_option cbv.maxSteps 2000000

private theorem hello_image : program helloSource "hello" = some helloDecl := by
  unfold program IOFront.prepare
  rw [IOReader.read_toUTF8]
  cbv
private theorem echo_image : program textSource "echo" = some echoDecl := by
  unfold program IOFront.prepare
  rw [IOReader.read_toUTF8]
  cbv

/-- Hello writes the thirteen UTF-8 text bytes and LF to stdout, records one request,
and returns Unit while preserving stdin, stderr, and the entire filesystem. -/
theorem hello_output (w : World) (quiet : w.schedule = []) :
    run handle (source (program helloSource) 1 "hello" []) w =
      (.ok .unit, {w with stdout := w.stdout ++ lineBytes "Hello, world!",
                          requests := w.requests ++ [.print "Hello, world!"]}) := by
  simp only [source, hello_image]
  change run handle (.ask (.print "Hello, world!") (fun _ => .done Val.unit) (some 24)) w = _
  cases w with
  | mk d ticks qs =>
    change ticks = [] at quiet
    subst ticks
    simp [run, handle, respond, service]

private def echoStep (next : Tree Val) : Reply .nextLine → Tree Val
  | (false, _) => .done .unit
  | (true, s) => .ask (.print s) (fun _ => next) (some 176)

private theorem echo_unfold {p : Program} (image : p "echo" = some echoDecl) (depth : Nat) :
    source p (depth+1) "echo" [] =
      .ask .nextLine (echoStep (source p depth "echo" [])) (some 127) := by
  simp only [source, image]
  apply congrArg (fun k => Tree.ask .nextLine k (some 127))
  funext reply
  rcases reply with ⟨flag, text⟩
  cases flag <;> rfl

/-- A sequence of successful line reads followed by normal EOF. The byte splitter is
    the same `nextInput` used by the host. The premises also allow mixed line endings. -/
inductive Reads : Bytes → List String → Prop where
  | eof : Reads [] []
  | line (got : nextInput input = (.ok (some s), rest)) (more : Reads rest ss) : Reads input (s::ss)

def echoRequests : List String → List Request
  | [] => [.nextLine]
  | s :: ss => .nextLine :: .print s :: echoRequests ss

def echoBytes (lines : List String) : Bytes := lines.flatMap lineBytes

private def world (d : Devices) (ins outs : Bytes) (qs : List Request) : World :=
  {toDevices := {d with stdin := ins, stdout := outs}, requests := qs}

private theorem echo_go {ins : Bytes} {lines : List String} (h : Reads ins lines)
    (d : Devices) (out : Bytes) (qs : List Request) :
    run handle (source (program textSource) (lines.length+1) "echo" []) (world d ins out qs) =
      (.ok .unit, world d [] (out ++ echoBytes lines) (qs ++ echoRequests lines)) := by
  induction h generalizing out qs with
  | eof =>
    rw [show ([] : List String).length + 1 = 0 + 1 by rfl, echo_unfold echo_image]
    simp [run, handle, respond, service, world, nextInput, echoStep, echoBytes, echoRequests]
    rfl
  | @line ins rest s ss got more ih =>
    rw [List.length_cons, echo_unfold echo_image]
    simp [run, handle, respond, service, world, got, echoStep, echoBytes, echoRequests]
    simp only [Except.map, Option.elim, run, handle, respond, service,
      List.head?_nil, Option.getD_none, Bool.or_false, List.drop_nil]
    have logs : (qs ++ [.nextLine, .print s]) ++ echoRequests ss =
        qs ++ .nextLine :: .print s :: echoRequests ss := by rw [List.append_assoc]; rfl
    rw [← logs]
    change run handle (source (program textSource) (ss.length + 1) "echo" [])
      (world d rest (out ++ lineBytes s) ((qs ++ [.nextLine]) ++ [.print s])) = _
    have first : (qs ++ [.nextLine]) ++ [.print s] = qs ++ [.nextLine, .print s] := by
      rw [List.append_assoc]; rfl
    rw [first, ih]
    simp only [world, echoBytes, List.append_assoc]

/-- Exact complete host state and return after all lines and the final EOF read.
    Existing output and request history are preserved. -/
theorem echo_all_lines (w : World) (lines : List String) (input : Reads w.stdin lines)
    (quiet : w.schedule = []) :
    run handle (source (program textSource) (lines.length+1) "echo" []) w =
      (.ok .unit, {w with stdin := [], stdout := w.stdout ++ echoBytes lines,
                          requests := w.requests ++ echoRequests lines}) := by
  cases w with
  | mk d ticks qs =>
    change ticks = [] at quiet
    subst ticks
    exact echo_go input d d.stdout qs

/-- Every finite list of LF-free strings, including blank lines, non-ASCII text, and
trailing CR characters, can be supplied exactly by encoding each line with CRLF. -/
def crlfInput (lines : List String) : Bytes := lines.flatMap fun s => bytes s ++ [13, 10]

theorem reads_crlf (lines : List String) (clean : ∀ s ∈ lines, (10 : UInt8) ∉ bytes s) :
    Reads (crlfInput lines) lines := by
  induction lines with
  | nil => exact .eof
  | cons s ss ih =>
    have h := clean s (List.mem_cons_self ..)
    have clean' : (10 : UInt8) ∉ bytes s ++ [13] := by simp [h]
    have step := nextInput_terminated (bytes s ++ [13]) (crlfInput ss) clean'
    apply Reads.line (rest := crlfInput ss) _ (ih (fun t ht => clean t (List.mem_cons_of_mem _ ht)))
    simpa [crlfInput, List.append_assoc, decode_bytes, Except.map] using step

/-- The compiler executes the same complete echo, including the terminal EOF request. -/
theorem compiled_echo_all_lines (w : World) (lines : List String) (input : Reads w.stdin lines)
    (quiet : w.schedule = []) :
    run handle (native (compileProgram (program textSource)) (lines.length+1) "echo" []) w =
      (.ok .unit, {w with stdin := [], stdout := w.stdout ++ echoBytes lines,
                          requests := w.requests ++ echoRequests lines}) := by
  rw [run_equiv, echo_all_lines w lines input quiet]

end Risp.IOExamples
