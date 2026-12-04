import Std

/-! Algebraic operations at the boundary between a Risp invocation and its host.
A request carries its payload; its response type determines what execution may
observe. A failing operation can change host state, including emitting part of
a stream or file write. -/
namespace Risp.IOEffects

inductive Effect where
  | print | eprint | readLine | nextLine | readFile | writeFile | signalPending | listDir | envGet | runProcess
  | copyFile | renamePath | removeFile | makeDir | removeDir | glob
  | readFileBytes | writeFileBytes | readStdinBytes | writeStdoutBytes | writeStderrBytes | runPipeline | pipelineBytes
  | fileInfo | unixTime | sleepMs | appendFile | tempFile | runProcessWith | pathWithin | replaceCopy
  deriving DecidableEq, Repr, Inhabited, BEq, ReflBEq, LawfulBEq

/-- Canonical CLI order shared by parsing and the row solvers. -/
def Effect.all : List Effect :=
  [.print, .eprint, .readLine, .nextLine, .readFile, .writeFile, .signalPending,
   .listDir, .envGet, .runProcess, .copyFile, .renamePath, .removeFile, .makeDir, .removeDir, .glob,
   .readFileBytes, .writeFileBytes, .readStdinBytes, .writeStdoutBytes, .writeStderrBytes, .runPipeline, .pipelineBytes,
   .fileInfo, .unixTime, .sleepMs, .appendFile, .tempFile, .runProcessWith, .pathWithin, .replaceCopy]

@[simp] theorem Effect.mem_all (op : Effect) : op ∈ Effect.all := by
  cases op <;> simp [Effect.all]

inductive Request where
  | print (text : String)
  | eprint (text : String)
  | readLine
  | nextLine
  | readFile (path : String)
  | writeFile (path text : String)
  | signalPending
  | listDir (path : String)
  | envGet (name : String)
  | runProcess (program : String) (args : List String)
  | copyFile (source destination : String)
  | renamePath (source destination : String)
  | removeFile (path : String)
  | makeDir (path : String)
  | removeDir (path : String)
  | glob (base pattern : String)
  | readFileBytes (path : String)
  | writeFileBytes (path : String) (payload : List UInt8)
  | readStdinBytes (max : UInt32)
  | writeStdoutBytes (payload : List UInt8)
  | writeStderrBytes (payload : List UInt8)
  | runPipeline (commands : List (List String)) (input output : String)
  | pipelineBytes (commands : List (List String)) (input : List UInt8)
  | fileInfo (path : String)
  | unixTime
  | sleepMs (ms : UInt32)
  | appendFile (path text : String)
  | tempFile
  | runProcessWith (program : String) (argv : List String) (cwd : String)
      (environment : List (String × String)) (timeoutMs : UInt32)
  | replaceCopy (source destination : String)
  | pathWithin (path root : String)
  | attempt (request : Request)
  deriving DecidableEq, Repr, Inhabited, BEq

def Request.effect : Request → Effect
  | .print _ => .print
  | .eprint _ => .eprint
  | .readLine => .readLine
  | .nextLine => .nextLine
  | .readFile _ => .readFile
  | .writeFile _ _ => .writeFile
  | .signalPending => .signalPending
  | .listDir _ => .listDir
  | .envGet _ => .envGet
  | .runProcess .. => .runProcess
  | .copyFile .. => .copyFile
  | .renamePath .. => .renamePath
  | .removeFile _ => .removeFile
  | .makeDir _ => .makeDir
  | .removeDir _ => .removeDir
  | .glob .. => .glob
  | .readFileBytes .. => .readFileBytes
  | .writeFileBytes .. => .writeFileBytes
  | .readStdinBytes .. => .readStdinBytes
  | .writeStdoutBytes .. => .writeStdoutBytes
  | .writeStderrBytes .. => .writeStderrBytes
  | .runPipeline .. => .runPipeline
  | .pipelineBytes .. => .pipelineBytes
  | .fileInfo .. => .fileInfo
  | .unixTime => .unixTime
  | .sleepMs .. => .sleepMs
  | .appendFile .. => .appendFile
  | .tempFile => .tempFile
  | .runProcessWith .. => .runProcessWith
  | .replaceCopy .. => .replaceCopy
  | .pathWithin .. => .pathWithin
  | .attempt q => q.effect

def Effect.name : Effect → String
  | .print => "print"
  | .eprint => "eprint"
  | .readLine => "read-line"
  | .nextLine => "next-line"
  | .readFile => "read-file"
  | .writeFile => "write-file"
  | .signalPending => "signal-pending"
  | .listDir => "list-dir"
  | .envGet => "env-get"
  | .runProcess => "run-process"
  | .copyFile => "copy-file"
  | .renamePath => "rename-path"
  | .removeFile => "remove-file"
  | .makeDir => "make-dir"
  | .removeDir => "remove-dir"
  | .glob => "glob"
  | .readFileBytes => "read-file-bytes"
  | .writeFileBytes => "write-file-bytes"
  | .readStdinBytes => "read-stdin-bytes"
  | .writeStdoutBytes => "write-stdout-bytes"
  | .writeStderrBytes => "write-stderr-bytes"
  | .runPipeline => "run-pipeline"
  | .pipelineBytes => "pipeline-bytes"
  | .fileInfo => "file-info"
  | .unixTime => "unix-time"
  | .sleepMs => "sleep-ms"
  | .appendFile => "append-file"
  | .tempFile => "temp-file"
  | .runProcessWith => "run-process-with"
  | .replaceCopy => "replace-copy"
  | .pathWithin => "path-within"

def Reply : Request → Type
  | .print _ | .eprint _ | .writeFile _ _ => Unit
  | .readLine | .readFile _ => String
  | .nextLine => Bool × String
  | .signalPending => Bool
  | .copyFile .. | .renamePath .. | .removeFile _ | .makeDir _ | .removeDir _ => Unit
  | .listDir _ | .glob .. => List String
  | .envGet _ => Bool × String
  | .runProcess .. => UInt32 × String × String
  | .readFileBytes .. | .readStdinBytes .. => List UInt8
  | .writeFileBytes .. | .writeStdoutBytes .. | .writeStderrBytes .. => Unit
  | .runPipeline .. => List UInt32
  | .pipelineBytes .. => List UInt32 × List UInt8
  | .fileInfo _ => String × Int64 × Int64
  | .unixTime => Int64
  | .sleepMs _ | .appendFile .. => Unit
  | .tempFile => String
  | .runProcessWith .. => UInt32 × String × String
  | .replaceCopy .. => Unit
  | .pathWithin .. => Bool
  | .attempt q => Except String (Reply q)

abbrev Handler (σ : Type) := (q : Request) → σ → Except String (Reply q) × σ

inductive Tree (α : Type) where
  | done (value : α)
  | failed (reason : String)
  | cutoff
  | ask (q : Request) (k : Reply q → Tree α) (site : Option Nat := none)

/-- Sequencing preserves the order of requests and short-circuits on failure. -/
def Tree.bind (t : Tree α) (f : α → Tree β) : Tree β :=
  match t with
  | .done a => f a
  | .failed reason => .failed reason
  | .cutoff => .cutoff
  | .ask q k site => .ask q (fun r => (k r).bind f) site

@[simp] theorem Tree.bind_done (a : α) (f : α → Tree β) :
    (.done a : Tree α).bind f = f a := rfl
@[simp] theorem Tree.bind_failed (e : String) (f : α → Tree β) :
    (.failed e : Tree α).bind f = .failed e := rfl
@[simp] theorem Tree.bind_cutoff (f : α → Tree β) :
    (.cutoff : Tree α).bind f = .cutoff := rfl
@[simp] theorem Tree.bind_ask (q : Request) (k : Reply q → Tree α)
    (site : Option Nat) (f : α → Tree β) :
    (Tree.ask q k site).bind f = .ask q (fun r => (k r).bind f) site := rfl

theorem Tree.bind_assoc (t : Tree α) (f : α → Tree β) (g : β → Tree γ) :
    (t.bind f).bind g = t.bind (fun a => (f a).bind g) := by
  induction t with
  | done | failed | cutoff => rfl
  | ask q k site ih => simp [ih]

@[simp] theorem Tree.bind_pure (t : Tree α) : t.bind Tree.done = t := by
  induction t with
  | done | failed | cutoff => rfl
  | ask q k site ih => simp [ih]

def perform (q : Request) : Tree (Reply q) := .ask q .done

def performAt (offset : Nat) (q : Request) : Tree (Reply q) :=
  .ask q .done (some offset)

def locatedError (q : Request) (site : Option Nat) (reason : String) : String :=
  match site with
  | none => reason
  | some n => s!"HostError at byte {n}: {q.effect.name}: {reason}"

def run (h : Handler σ) (t : Tree α) (s : σ) : Except String α × σ :=
  match t with
  | .done a => (.ok a, s)
  | .failed reason => (.error reason, s)
  | .cutoff => (.error "call depth limit", s)
  | .ask q k site =>
    match h q s with
    | (.ok r, s') => run h (k r) s'
    | (.error reason, s') => (.error (locatedError q site reason), s')

/-- Host operations in the left computation finish before the right computation begins. -/
theorem run_bind (h : Handler σ) (t : Tree α) (f : α → Tree β) (s : σ) :
    run h (t.bind f) s =
      match run h t s with
      | (.ok a, s') => run h (f a) s'
      | (.error e, s') => (.error e, s') := by
  induction t generalizing s with
  | done | failed | cutoff => rfl
  | ask q k site ih =>
    cases hr : h q s with
    | mk r s' => cases r <;> simp [run, hr, ih]

end Risp.IOEffects
