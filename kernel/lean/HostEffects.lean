import IOEffects
import PathGlob

/-! A byte-observable host for the algebraic operations. A tick describes external events
since the preceding request. A signal delivered after the current poll is represented on the
next tick. Errors can consume input or commit a prefix of a write, even part of a UTF-8
character. The finite virtual filesystem uses canonical POSIX paths. -/
namespace Risp.HostEffects
open IOEffects

abbrev Bytes := List UInt8
abbrev Files := String → Option Bytes

def bytes (s : String) : Bytes := s.toUTF8.data.toList

def decode (b : Bytes) : Except String String :=
  match String.fromUTF8? ⟨b.toArray⟩ with
  | some s => .ok s
  | none => .error "invalid UTF-8"

/-- All strings are written as UTF-8 with no normalization. -/
theorem decode_bytes (s : String) : decode (bytes s) = .ok s := by
  cases s with
  | ofByteArray b valid =>
    cases b
    simp [decode, bytes, String.fromUTF8?, String.toUTF8, String.fromUTF8, valid]

def store (fs : Files) (path : String) (content : Bytes) : Files :=
  fun p => if p = path then some content else fs p

@[simp] theorem store_same (fs : Files) (p : String) (b : Bytes) :
    store fs p b p = some b := by simp [store]

theorem store_other (fs : Files) (p q : String) (b : Bytes) (hne : q ≠ p) :
    store fs p b q = fs q := by simp [store, hne]

/-- A child process can change or delete files even if collecting its output fails. -/
structure ProcessResult where
  reply : Except String (UInt32 × String × String)
  changes : List (String × Option Bytes) := []

/-- A pipeline may consume input and commit stream or file changes before reporting an error. -/
inductive PipelineRoute where
  | paths (input output : String)
  | buffer (input : Bytes)
  deriving DecidableEq, Repr

structure PipelineResult where
  reply : Except String (List UInt32 × Bytes)
  stdinConsumed : Nat := 0
  stdout : Bytes := []
  stderr : Bytes := []
  changes : List (String × Option Bytes) := []

structure Devices where
  /-- Optional per-read delivery limits for a pipe or terminal that returns short chunks. -/
  stdinChunks : List Nat := []
  stdin : Bytes := []
  stdout : Bytes := []
  stderr : Bytes := []
  files : Files := fun _ => none
  pending : Bool := false
  signalsEnabled : Bool := false
  directoryEntries : String → Option (List String) := fun p => if p == "." || p == "/" then some [] else none
  environment : String → Option String := fun _ => none
  process : String → List String → Files → ProcessResult := fun _ _ _ => ⟨.error "executable not found", []⟩
  /-- Metadata can describe symlinks and other entries supplied by the environment. -/
  fileInfoReply : String → Option (String × Int64 × Int64) := fun _ => none
  wallMillis : Int := 0
  resolvePath : String → Except String String := .ok
  tempPaths : List String := []
  managedTemps : List String := []
  configuredProcess : String → List String → String → List (String × String) → UInt32 → Files → ProcessResult :=
    fun _ _ _ _ _ _ => ⟨.error "executable not found", []⟩
  filePaths : List String := []
  pipeline : List (List String) → PipelineRoute → Bytes → Files → PipelineResult :=
    fun _ _ _ _ => {reply := .error "pipeline unavailable"}
  dirPaths : List String := []

inductive Fault where
  | before (message : String)
  /-- For streams, a full-length prefix includes flush failures. For files the target has
  already been created or truncated. Use `before` for failure opening the file. -/
  | writePrefix (count : Nat) (message : String)
  | consumeInput (count : Nat) (message : String)
  /-- Failure after processing an initial prefix of a recursive directory creation. -/
  | mkdirPrefix (components : Nat) (message : String)
  deriving Repr, DecidableEq

structure Tick where
  signal : Bool := false
  fault : Option Fault := none
  deriving Repr, DecidableEq, Inhabited

structure World extends Devices where
  schedule : List Tick := []
  requests : List Request := []

/-- Consume through the first LF. Strip CR only as part of CRLF. At EOF a nonempty
unterminated line is returned exactly once. Invalid UTF-8 consumes the offending line. -/
def nextInput (input : Bytes) : Except String (Option String) × Bytes :=
  if input.isEmpty then (.ok none, []) else
    let beforeLF := fun (b : UInt8) => b != 10
    let line := input.takeWhile beforeLF
    let tail := input.dropWhile beforeLF
    let content := if !tail.isEmpty && line.getLast? == some 13 then line.dropLast else line
    ((decode content).map some, tail.drop 1)

/-- A terminated line consumes one LF and any CR immediately before it. -/
theorem nextInput_terminated (line rest : Bytes) (h : (10 : UInt8) ∉ line) :
    nextInput (line ++ 10 :: rest) =
      ((decode (if line.getLast? == some 13 then line.dropLast else line)).map some, rest) := by
  have skip : ∀ b ∈ line, (b != (10 : UInt8)) = true := by
    intro b hb
    exact bne_iff_ne.mpr (fun eq => h (eq ▸ hb))
  simp [nextInput, List.takeWhile_append_of_pos skip, List.dropWhile_append_of_pos skip,
    List.takeWhile, List.dropWhile]

/-- Without a final LF the last byte is preserved, including a trailing CR. -/
theorem nextInput_unterminated (line : Bytes) (hne : line ≠ []) (h : (10 : UInt8) ∉ line) :
    nextInput line = ((decode line).map some, []) := by
  have skip : ∀ b ∈ line, (b != (10 : UInt8)) = true := by
    intro b hb
    exact bne_iff_ne.mpr (fun eq => h (eq ▸ hb))
  have take : line.takeWhile (· != 10) = line := by
    simpa using (List.takeWhile_append_of_pos (l₂ := []) skip)
  have drop : line.dropWhile (· != 10) = [] := by
    simpa using (List.dropWhile_append_of_pos (l₂ := []) skip)
  simp [nextInput, List.isEmpty_iff, hne, take, drop]

def lineBytes (text : String) := bytes text ++ [10]

private def withInfo (d : Devices) (p : String) (info : Option (String × Int64 × Int64)) :=
  fun path => if path = p then info else d.fileInfoReply path

private def regularInfo (d : Devices) (data : Bytes) : String × Int64 × Int64 :=
  ("file",Int64.ofInt data.length,Int64.ofInt (d.wallMillis / 1000))

/-- Keep the directory index coherent with writes, truncation and child edits.
Paths in this virtual filesystem have lexical identity. -/
def deviceWrite (d : Devices) (path : String) (data : Bytes) : Devices :=
  {d with files := store d.files path data, filePaths := path :: d.filePaths,
          fileInfoReply := withInfo d path (some (regularInfo d data))}

/-- The concrete filesystem accepts canonical POSIX names. Redundant slashes and
current-directory components are collapsed. Parent components keep their lexical
identity; alias resolution and symlinks belong to the host. -/
def canonical (path : String) : String :=
  if !path.isEmpty && !path.toList.contains '/' then path else
  let suffix := "/".intercalate ((path.splitOn "/").filter fun x => !x.isEmpty && x != ".")
  if path.startsWith "/" then "/" ++ suffix else if suffix.isEmpty then "." else suffix

private def childPath (dir name : String) : String :=
  if dir == "." then name else if dir == "/" then "/" ++ name else dir ++ "/" ++ name

/-- Non-root prefixes of a path, from its first component to itself. -/
def prefixes (p : String) : List String := Id.run do
  let mut parent := if p.startsWith "/" then "/" else "."
  let mut result := []
  for segment in (p.splitOn "/").filter (fun x => !x.isEmpty && x != ".") do
    parent := childPath parent segment
    result := parent :: result
  return result.reverse

private def parentOf (p : String) : String :=
  ((prefixes p).dropLast.getLast?).getD (if p.startsWith "/" then "/" else ".")

private def rootPath (p : String) : Bool := p == "." || p == "/"

def validName (s : String) : Bool := !s.isEmpty && !s.contains (Char.ofNat 0)

def writableIn (dirs : String → Option (List String)) (p : String) : Bool :=
  validName p && !rootPath (canonical p) && (dirs (canonical p)).isNone &&
    (dirs (parentOf (canonical p))).isSome

def writable (d : Devices) (p : String) := writableIn d.directoryEntries p

/-- Merge the initial directory listing with the current images of its children. -/
def directory (d : Devices) (dir : String) : Except String (List String) := do
  let base ← (d.directoryEntries dir).elim (.error "directory not found") pure
  let entries := (d.filePaths ++ d.dirPaths).foldl (fun names p => Id.run do
    if rootPath p || parentOf p != dir then return names
    let some name := (p.splitOn "/").getLast? | return names
    if (d.files p).isSome || (d.directoryEntries p).isSome then return name :: names
    return names.filter (· != name)) base
  return entries.eraseDups.mergeSort

private def setDir (d : Devices) (p : String) (children : Option (List String)) : Devices :=
  {d with
    fileInfoReply := withInfo d p (children.map fun _ => ("directory",0,Int64.ofInt (d.wallMillis / 1000)))
    directoryEntries := fun path => if path = p then children else d.directoryEntries path
    dirPaths := p :: d.dirPaths}

private def eraseFile (d : Devices) (p : String) : Devices :=
  {d with files := fun path => if path = p then none else d.files path, filePaths := p :: d.filePaths,
          fileInfoReply := withInfo d p none}

private def createOne (d : Devices) (p : String) : Devices :=
  if (d.directoryEntries p).isSome then d else setDir d p (some [])

private def makeDirectory (d : Devices) (p : String) : Except String Devices := do
  if p.contains (Char.ofNat 0) then throw "invalid path"
  let paths := prefixes (canonical p)
  if paths.any (fun path => (d.files path).isSome) then throw "a path component is a file"
  return paths.foldl createOne d

private def copyBytes (d : Devices) (src dst : String) : Except String Bytes := do
  unless validName src && validName dst do throw "invalid path"
  let some data := d.files (canonical src) | throw "source file not found"
  if canonical src == canonical dst then throw "source and destination are the same file"
  unless writable d dst do throw "destination is not writable"
  return data

private def below (root p : String) : Bool := p.startsWith (root ++ "/")

private def rebase (src dst p : String) : String := dst ++ (p.drop src.length).toString

/-- For each post-rename path, give its corresponding pre-rename path.
Old source names are removed and every destination descendant is rebased. -/
def beforeRename (src dst path : String) : Option String :=
  if path == dst then some src
  else if below dst path then some (rebase dst src path)
  else if path == src || below src path then none else some path

/-- Rename a subtree using one pre-rename snapshot. Keep tombstones in the
enumerable index so listings of both parents pick up deletions and insertions. -/
private def moveTree (d : Devices) (src dst : String) : Devices := Id.run do
  let moved (paths : List String) :=
    src :: dst :: (paths.filterMap fun path =>
      if path == src || below src path then some (rebase src dst path) else none) ++ paths
  return {d with
    fileInfoReply := fun p => (beforeRename src dst p).bind d.fileInfoReply
    files := fun p => (beforeRename src dst p).bind d.files
    directoryEntries := fun p => (beforeRename src dst p).bind d.directoryEntries
    filePaths := moved d.filePaths
    dirPaths := moved d.dirPaths}

/-- Namespace checks for a POSIX rename in the virtual filesystem. -/
def renameAllowed (d : Devices) (source target : String) : Except String Unit := do
  unless validName source && validName target do throw "invalid path"
  let src := canonical source
  let dst := canonical target
  if rootPath src || rootPath dst then throw "cannot rename a filesystem root"
  let isDir := (d.directoryEntries src).isSome
  unless isDir || (d.files src).isSome do throw "source not found"
  if src == dst then return ()
  unless (d.directoryEntries (parentOf dst)).isSome do throw "destination parent not found"
  if isDir then
    if below src dst then throw "destination is inside source"
    if (d.files dst).isSome then throw "destination is a file"
    if (d.directoryEntries dst).isSome then
      unless (← directory d dst).isEmpty do throw "destination directory is not empty"
  else if (d.directoryEntries dst).isSome then throw "destination is a directory"
  return ()

private def renameEntry (d : Devices) (source target : String) : Except String Devices := do
  renameAllowed d source target
  if canonical source == canonical target then return d
  return moveTree d (canonical source) (canonical target)

private def removeFile (d : Devices) (raw : String) : Except String Devices := do
  unless validName raw do throw "invalid path"
  let p := canonical raw
  unless (d.files p).isSome do throw "file not found"
  return eraseFile d p

private def removeDirectory (d : Devices) (raw : String) : Except String Devices := do
  unless validName raw do throw "invalid path"
  let p := canonical raw
  if rootPath p then throw "cannot remove a filesystem root"
  unless (← directory d p).isEmpty do throw "directory is not empty"
  return setDir d p none

/-- Visible names below the base before interpreting a pattern. The inventory
contains regular files and directories, including empty directories. -/
def relativeInventory (d : Devices) (dir : String) : Except String (List String) := do
  let direct ← directory d dir
  let knownDirs := (dir :: d.dirPaths).eraseDups.filter fun p => (d.directoryEntries p).isSome
  let mut candidates := direct.map (childPath dir)
  for p in knownDirs do
    candidates := (← directory d p).map (childPath p) ++ candidates
  let pre := if dir == "." then "" else if dir == "/" then "/" else dir ++ "/"
  let rel := candidates.filterMap fun p =>
    if dir == "." && p.startsWith "/" || p == dir || !p.startsWith pre then none
    else some ((p.drop pre.length).toString)
  return rel

private def globPaths (d : Devices) (base pattern : String) : Except String (List String) := do
  let compiled ← PathGlob.compile pattern
  unless validName base do throw "invalid directory"
  let candidates ← relativeInventory d (canonical base)
  return (candidates.filter (PathGlob.matches compiled)).eraseDups.mergeSort

private def update (original : Devices) (result : Except String Devices) :
    Except String Unit × Devices :=
  match result with
  | .ok d => (.ok (), d)
  | .error msg => (.error msg, original)

/-- A successful pipeline reports one exit status for each direct child. -/
def PipelineResult.checked (commands : List (List String)) (r : PipelineResult) :
    Except String (List UInt32 × Bytes) := do
  let answer ← r.reply
  unless answer.1.length == commands.length do throw "pipeline status count mismatch"
  return answer

theorem PipelineResult.status_count {commands : List (List String)} {r : PipelineResult}
    {statuses : List UInt32} {out : Bytes} (h : r.checked commands = .ok (statuses, out)) :
    statuses.length = commands.length := by
  cases eq : r.reply with
  | error => simp [checked, eq, bind, Except.bind] at h
  | ok pair =>
    obtain ⟨codes, buffer⟩ := pair
    by_cases count : codes.length = commands.length <;>
      simp [checked, eq, count, pure, Except.pure, bind, Except.bind, throw, throwThe] at h
    obtain ⟨rfl,rfl⟩ := h
    exact count

private def childFileInfo (d : Devices) (changes : List (String × Option Bytes)) :=
  changes.foldl (fun infos (p,b) => fun path =>
    if p == path then b.map (regularInfo d) else infos path) d.fileInfoReply

private def pipelineState (d : Devices) (r : PipelineResult) : Devices :=
  {d with stdin := d.stdin.drop r.stdinConsumed, stdout := d.stdout ++ r.stdout,
          stderr := d.stderr ++ r.stderr,
          files := r.changes.foldl (fun fs (p,b) => fun path => if p == path then b else fs path) d.files,
          fileInfoReply := childFileInfo d r.changes, filePaths := r.changes.map Prod.fst ++ d.filePaths}

def validateCommands (commands : List (List String)) : Except String Unit := do
  if commands.isEmpty then throw "pipeline needs at least one command"
  for argv in commands do
    if (argv.head?.getD "").isEmpty then throw "pipeline stage needs an executable"
    if argv.any (·.contains (Char.ofNat 0)) then throw "NUL in pipeline argv"

private def runPipeline (commands : List (List String)) (route : PipelineRoute) (d : Devices) :
    Except String (List UInt32 × Bytes) × Devices :=
  match validateCommands commands with
  | .error msg => (.error msg, d)
  | .ok () =>
    let r := d.pipeline commands route d.stdin d.files
    (r.checked commands, pipelineState d r)

theorem invalid_pipeline_preserves_devices (commands : List (List String)) (route : PipelineRoute)
    (d : Devices) (msg : String) (invalid : validateCommands commands = .error msg) :
    runPipeline commands route d = (.error msg, d) := by simp [runPipeline, invalid]

/-- Successful device behavior, plus data-dependent errors such as EOF and invalid text. -/
def service : (q : Request) → Devices → Except String (Reply q) × Devices
  | .print text, d => (.ok (), {d with stdout := d.stdout ++ lineBytes text})
  | .readFileBytes path, d => ((d.files (canonical path)).elim (.error "file not found") .ok, d)
  | .writeFileBytes path b, d =>
    if writable d path then (.ok (), deviceWrite d (canonical path) b)
    else (.error "destination is not writable", d)
  | .readStdinBytes max, d =>
    if max == 0 then (.error "stdin chunk size must be positive", d) else
    let delivery := min 65536 (Nat.max 1 (d.stdinChunks.head?.getD 65536))
    let n := min max.toNat delivery
    (.ok (d.stdin.take n), {d with stdin := d.stdin.drop n, stdinChunks := d.stdinChunks.drop 1})
  | .writeStdoutBytes b, d => (.ok (), {d with stdout := d.stdout ++ b})
  | .writeStderrBytes b, d => (.ok (), {d with stderr := d.stderr ++ b})
  | .runPipeline cmds input output, d =>
    let r := runPipeline cmds (.paths input output) d
    (r.1.map Prod.fst, r.2)
  | .pipelineBytes cmds input, d => runPipeline cmds (.buffer input) d
  | .fileInfo raw, d =>
    let p := canonical raw
    let fallback := match d.files p with
      | some bs => ("file",Int64.ofInt bs.length,0)
      | none => if (d.directoryEntries p).isSome then ("directory",0,0) else ("missing",0,0)
    (if validName raw then .ok ((d.fileInfoReply p).getD fallback) else .error "invalid path", d)
  | .unixTime, d => (.ok (Int64.ofInt (d.wallMillis / 1000)), d)
  | .sleepMs n, d => (.ok (), {d with wallMillis := d.wallMillis + n.toNat})
  | .appendFile p text, d =>
    if writable d p then (.ok (), deviceWrite d (canonical p) ((d.files (canonical p)).getD [] ++ bytes text))
    else (.error "destination is not writable",d)
  | .tempFile, d => match d.tempPaths with
    | [] => (.error "temporary file unavailable",d)
    | p::ps => if writable d p && (d.files (canonical p)).isNone then
        (.ok p, {deviceWrite d (canonical p) [] with tempPaths := ps, managedTemps := p :: d.managedTemps})
      else (.error "temporary file unavailable",d)
  | .replaceCopy src dst, d =>
    let path := canonical src
    let regular := (d.fileInfoReply path).all (fun m => m.1 == "file")
    if validName src && regular && writable d dst then
      match d.files path with
      | some data => (.ok (), deviceWrite d (canonical dst) data)
      | none => (.error "source is not a regular file",d)
    else (.error "invalid replacement", d)
  | .pathWithin p root, d =>
    (do
      let path ← d.resolvePath (canonical p)
      let base ← d.resolvePath (canonical root)
      pure (path == base || (prefixes path).dropLast.contains base || (base == "." && !path.startsWith "/") ||
        (base == "/" && path.startsWith "/")),d)
  | .runProcessWith p args cwd env ms, d =>
    let child := d.configuredProcess p args cwd env ms d.files
    let files := child.changes.foldl (fun fs (p,b) => fun path => if p == path then b else fs path) d.files
    (child.reply, {d with files, fileInfoReply := childFileInfo d child.changes, filePaths := child.changes.map Prod.fst ++ d.filePaths})
  | .eprint text, d => (.ok (), {d with stderr := d.stderr ++ lineBytes text})
  | .readLine, d =>
    let (r, rest) := nextInput d.stdin
    (r.bind (fun line => line.elim (.error "end of input") .ok), {d with stdin := rest})
  | .nextLine, d =>
    let (r, rest) := nextInput d.stdin
    (r.map (fun line => line.elim (false, "") (fun s => (true, s))), {d with stdin := rest})
  | .readFile path, d =>
    ((d.files (canonical path)).elim (.error "file not found") decode, d)
  | .writeFile path text, d =>
    if writable d path then (.ok (), deviceWrite d (canonical path) (bytes text))
    else (.error "destination is not writable", d)
  | .copyFile src dst, d => update d ((copyBytes d src dst).map (deviceWrite d (canonical dst)))
  | .renamePath src dst, d => update d (renameEntry d src dst)
  | .removeFile path, d => update d (removeFile d path)
  | .makeDir path, d => update d (makeDirectory d path)
  | .removeDir path, d => update d (removeDirectory d path)
  | .glob dir pattern, d => (globPaths d dir pattern, d)
  | .signalPending, d =>
    if d.signalsEnabled then (.ok d.pending, {d with pending := false})
    else (.error "no interrupt source configured", d)
  | .listDir path, d => (if validName path then directory d (canonical path) else .error "invalid path", d)
  | .envGet name, d =>
    if name.isEmpty || name.contains '=' || name.contains (Char.ofNat 0) then (.error "invalid environment variable name", d)
    else (.ok ((d.environment name).isSome, (d.environment name).getD ""), d)
  | .runProcess program args, d =>
    let child := d.process program args d.files
    let files := child.changes.foldl (fun fs (p,b) => fun path => if p == path then b else fs path) d.files
    (child.reply, {d with files, fileInfoReply := childFileInfo d child.changes, filePaths := child.changes.map Prod.fst ++ d.filePaths})
  | .attempt q, d =>
    let (reply, d') := service q d
    (.ok reply, d')

private def attemptedWrite (q : Request) (d : Devices) (count : Nat) : Devices :=
  match q with
  | .print s => {d with stdout := d.stdout ++ (lineBytes s).take count}
  | .writeStdoutBytes b => {d with stdout := d.stdout ++ b.take count}
  | .writeStderrBytes b => {d with stderr := d.stderr ++ b.take count}
  | .writeFileBytes p b => if writable d p then deviceWrite d (canonical p) (b.take count) else d
  | .eprint s => {d with stderr := d.stderr ++ (lineBytes s).take count}
  | .appendFile p s => if writable d p then deviceWrite d (canonical p) ((d.files (canonical p)).getD [] ++ (bytes s).take count) else d
  | .writeFile p s => if writable d p then deviceWrite d (canonical p) ((bytes s).take count) else d
  | .copyFile src dst =>
    match copyBytes d src dst with
    | .ok b => deviceWrite d (canonical dst) (b.take count)
    | .error _ => d
  | _ => d

private def attemptedRead (q : Request) (d : Devices) (count : Nat) : Devices :=
  match q with
  | .readStdinBytes n => {d with stdin := d.stdin.drop (min count (min n.toNat 65536))}
  | .readLine | .nextLine => {d with stdin := d.stdin.drop count}
  | _ => d

def respond (q : Request) (d : Devices) (fault : Option Fault) : Except String (Reply q) × Devices :=
  match q with
  | .attempt req =>
    let (r, d') := respond req d fault
    (.ok r, d')
  | q => match fault with
    | none => service q d
    | some (.before msg) => (.error msg, d)
    | some (.writePrefix count msg) => (.error msg, attemptedWrite q d count)
    | some (.consumeInput count msg) => (.error msg, attemptedRead q d count)
    | some (.mkdirPrefix n msg) => (.error msg, match q with
      | .makeDir p => (((prefixes (canonical p)).take n).takeWhile (fun x => (d.files x).isNone)).foldl createOne d
      | _ => d)

theorem attempt_preserves_effect (q : Request) (d : Devices) (fault : Option Fault) :
    respond (.attempt q) d fault = (.ok (respond q d fault).1, (respond q d fault).2) := rfl

/-- Every request, successful or failed, consumes one scheduled tick (default: no event)
and is logged in order. Repeated signal deliveries coalesce until a successful poll. -/
def handle : Handler World := fun q w =>
  let tick := w.schedule.head?.getD {}
  let initial := {w.toDevices with pending := w.pending || tick.signal}
  let result := respond q initial tick.fault
  (result.1, {toDevices := result.2, schedule := w.schedule.drop 1,
              requests := w.requests ++ [q]})

/-- The namespace observed by a backup includes both contents and directory listings. -/
def diskImage (d : Devices) :=
  (d.files, d.directoryEntries, d.filePaths, d.dirPaths, d.fileInfoReply)

def previewEffects : List Effect := [.glob,.fileInfo,.unixTime,.pathWithin,.print]

/-- A failed lookup, a partial stdout write, and signal delivery all preserve the disk. -/
theorem preview_disk (q : Request) (d : Devices) (fault : Option Fault)
    (readOnly : q.effect ∈ previewEffects) :
    diskImage (respond q d fault).2 = diskImage d := by
  induction q with
  | attempt r ih => exact ih readOnly
  | _ =>
    simp [previewEffects, Request.effect] at readOnly
    all_goals cases fault with
      | none => rfl
      | some f => cases f <;> rfl

theorem preview_handle (q : Request) (w : World) (allowed : q.effect ∈ previewEffects) :
    diskImage (handle q w).2.toDevices = diskImage w.toDevices :=
  preview_disk q _ _ allowed

/-- A successful append updates both the byte count and the observed modification time. -/
theorem appended_info (d : Devices) (p text : String) (canWrite : writable d p = true)
    (valid : validName p = true) :
    let data := (d.files (canonical p)).getD [] ++ bytes text
    (service (.fileInfo p) (service (.appendFile p text) d).2).1 = .ok (regularInfo d data) := by
  simp [service,canWrite,valid,deviceWrite,withInfo]

/-- A fault before an atomic replacement publishes the new name leaves its old contents intact. -/
theorem replace_copy_interrupted (src dst msg : String) (d : Devices) (count : Nat) :
    respond (.replaceCopy src dst) d (some (.writePrefix count msg)) = (.error msg,d) := rfl

theorem append_prefix (p text msg : String) (n : Nat) (d : Devices) (ok : writable d p = true) :
    respond (.appendFile p text) d (some (.writePrefix n msg)) =
      (.error msg, deviceWrite d (canonical p) ((d.files (canonical p)).getD [] ++ (bytes text).take n)) := by
  simp [respond,attemptedWrite,ok]

@[simp] theorem handle_records (q : Request) (w : World) :
    (handle q w).2.requests = w.requests ++ [q] := rfl

@[simp] theorem handle_advances (q : Request) (w : World) :
    (handle q w).2.schedule = w.schedule.drop 1 := rfl

theorem print_streams (d : Devices) (s : String) :
    service (.print s) d = (.ok (), {d with stdout := d.stdout ++ bytes s ++ [10]}) := by
  simp [service, lineBytes, List.append_assoc]

theorem eprint_streams (d : Devices) (s : String) :
    service (.eprint s) d = (.ok (), {d with stderr := d.stderr ++ bytes s ++ [10]}) := by
  simp [service, lineBytes, List.append_assoc]

theorem read_after_write (d : Devices) (p s : String) (canWrite : writable d p = true) :
    (service (.readFile p) (service (.writeFile p s) d).2).1 = .ok s := by
  simp [service, canWrite, deviceWrite]
  exact decode_bytes s

/-- A round trip also preserves data with no UTF-8 representation. -/
theorem binary_read_after_write (d : Devices) (p : String) (payload : Bytes)
    (canWrite : writable d p = true) :
    (service (.readFileBytes p) (service (.writeFileBytes p payload) d).2).1 = .ok payload := by
  simp [service, canWrite, deviceWrite]
  rfl

theorem try_binary_write_prefix (d : Devices) (p msg : String) (payload : Bytes) (n : Nat)
    (canWrite : writable d p = true) :
    respond (.attempt (.writeFileBytes p payload)) d (some (.writePrefix n msg)) =
      (.ok (.error msg), deviceWrite d (canonical p) (payload.take n)) := by
  simp [respond, attemptedWrite, canWrite]

theorem read_bytes_partition (d : Devices) (n : UInt32) (positive : n ≠ 0) :
    ∃ chunk : Bytes, (service (.readStdinBytes n) d).1 = .ok chunk ∧
        chunk ++ (service (.readStdinBytes n) d).2.stdin = d.stdin ∧ chunk.length ≤ n.toNat := by
  refine ⟨d.stdin.take (min n.toNat (min 65536 (Nat.max 1 (d.stdinChunks.head?.getD 65536)))), ?_⟩
  simp [service, positive, List.take_append_drop, Nat.min_le_left]

/-- An interrupted write may leave an arbitrary byte prefix at its destination. -/
theorem file_write_prefix (d : Devices) (p s msg : String) (n : Nat) (canWrite : writable d p = true) :
    respond (.writeFile p s) d (some (.writePrefix n msg)) =
      (.error msg, deviceWrite d (canonical p) ((bytes s).take n)) := by
  simp [respond, attemptedWrite, canWrite]

/-- A copy preserves every byte, including invalid UTF-8, and leaves every other
file intact. Its reply has no dependency on a text decoder. -/
theorem copy_file (d : Devices) (src dst : String) (data : Bytes)
    (sourceName : validName src = true) (destName : validName dst = true)
    (source : d.files (canonical src) = some data)
    (distinct : canonical src ≠ canonical dst) (available : writable d dst = true) :
    service (.copyFile src dst) d = (.ok (), deviceWrite d (canonical dst) data) := by
  simp [service, update, copyBytes, sourceName, destName, source, distinct, available,
    pure, Except.pure, Except.map]
  rfl

/-- A copy error during the byte transfer leaves exactly the specified prefix,
even inside a UTF-8 scalar. Catching the error preserves this destination. -/
theorem try_copy_prefix (d : Devices) (src dst msg : String) (data : Bytes) (n : Nat)
    (sourceName : validName src = true) (destName : validName dst = true)
    (source : d.files (canonical src) = some data)
    (distinct : canonical src ≠ canonical dst) (available : writable d dst = true) :
    respond (.attempt (.copyFile src dst)) d (some (.writePrefix n msg)) =
      (.ok (.error msg), deviceWrite d (canonical dst) (data.take n)) := by
  simp [respond, attemptedWrite, copyBytes, sourceName, destName, source, distinct, available,
    pure, Except.pure]

/-- A successful move rekeys both file bytes and directory metadata for every
queried path, including descendants, and preserves unrelated file contents. -/
theorem rename_tree (d : Devices) (src dst p : String)
    (ok : renameAllowed d src dst = .ok ()) (distinct : canonical src ≠ canonical dst) :
    let after := service (.renamePath src dst) d
    after.1 = .ok () ∧
    after.2.files p = (beforeRename (canonical src) (canonical dst) p).bind d.files ∧
    after.2.directoryEntries p =
      (beforeRename (canonical src) (canonical dst) p).bind d.directoryEntries := by
  simp [service, update, renameEntry, ok, distinct, moveTree, bind, Except.bind, pure, Except.pure]
  exact ⟨rfl,rfl,rfl⟩

theorem rename_failure (d : Devices) (src dst msg : String)
    (invalid : renameAllowed d src dst = .error msg) :
    service (.renamePath src dst) d = (.error msg, d) := by
  simp [service, update, renameEntry, invalid, bind, Except.bind]
  rfl

/-- Removing a regular file clears its name without changing the other bytes. -/
theorem remove_one (d : Devices) (raw q : String) (valid : validName raw = true)
    (found : (d.files (canonical raw)).isSome = true) :
    let after := service (.removeFile raw) d
    after.1 = .ok () ∧ after.2.files q = (if q = canonical raw then none else d.files q) := by
  simp [service, update, removeFile, valid, found, eraseFile, pure, Except.pure]
  rfl

private theorem fold_create_known (ds : List String) (d : Devices) (p : String)
    (known : (d.directoryEntries p).isSome = true) :
    ((ds.foldl createOne d).directoryEntries p).isSome = true := by
  induction ds generalizing d with
  | nil => exact known
  | cons x xs ih =>
    apply ih
    by_cases existing : (d.directoryEntries x).isSome = true
    · simp [createOne, existing, known]
    · by_cases same : p = x <;> simp [createOne, existing, setDir, same, known]

private theorem fold_create_member (ds : List String) (d : Devices) (p : String)
    (member : p ∈ ds) : ((ds.foldl createOne d).directoryEntries p).isSome = true := by
  induction ds generalizing d with
  | nil => simp at member
  | cons x xs ih =>
    rcases List.mem_cons.mp member with h | h
    · subst x
      change ((xs.foldl createOne (createOne d p)).directoryEntries p).isSome = true
      apply fold_create_known xs (createOne d p) p
      by_cases known : (d.directoryEntries p).isSome = true <;> simp [createOne, setDir, known]
    · exact ih _ h

theorem mkdir_parents (d : Devices) (raw p : String) (member : p ∈ prefixes (canonical raw))
    (valid : raw.contains (Char.ofNat 0) = false)
    (clear : ((prefixes (canonical raw)).any (fun x => (d.files x).isSome)) = false) :
    let after := service (.makeDir raw) d
    after.1 = .ok () ∧ (after.2.directoryEntries p).isSome = true := by
  simp [service, update, makeDirectory, valid, clear, pure, Except.pure,
    fold_create_member _ d p member]
  rfl

theorem remove_empty_dir (d : Devices) (raw : String) (valid : validName raw = true)
    (named : canonical raw ≠ ".") (notRoot : canonical raw ≠ "/")
    (emptyDir : directory d (canonical raw) = .ok []) :
    let after := service (.removeDir raw) d
    after.1 = .ok () ∧ after.2.directoryEntries (canonical raw) = none ∧ after.2.files = d.files := by
  simp [service, update, removeDirectory, valid, named, notRoot, rootPath, emptyDir, setDir,
    bind, pure, Except.bind, Except.pure]
  rfl

theorem glob_members (d : Devices) (base pattern : String) (p : List PathGlob.Segment)
    (xs ys : List String) (s : String) (parsed : PathGlob.compile pattern = .ok p)
    (valid : validName base = true) (names : relativeInventory d (canonical base) = .ok xs)
    (ran : (service (.glob base pattern) d).1 = .ok ys) :
    s ∈ ys ↔ s ∈ xs ∧ PathGlob.matches p s = true := by
  simp [service, globPaths, parsed, valid, names, bind, pure, Except.bind, Except.pure] at ran
  have eq : (xs.filter (PathGlob.matches p)).eraseDups.mergeSort = ys := Except.ok.inj ran
  rw [← eq]
  simp [List.mem_eraseDups]

theorem stdout_write_prefix (d : Devices) (s msg : String) (n : Nat) :
    respond (.print s) d (some (.writePrefix n msg)) =
      (.error msg, {d with stdout := d.stdout ++ (lineBytes s).take n}) := rfl

theorem stderr_write_prefix (d : Devices) (s msg : String) (n : Nat) :
    respond (.eprint s) d (some (.writePrefix n msg)) =
      (.error msg, {d with stderr := d.stderr ++ (lineBytes s).take n}) := rfl

theorem read_eof (d : Devices) (h : d.stdin = []) :
    (service .readLine d).1 = .error "end of input" ∧
    (service .nextLine d).1 = .ok (false, "") := by
  rw [service, service, h]
  exact ⟨rfl, rfl⟩

theorem poll_consumes (d : Devices) (h : d.signalsEnabled = true) :
    service .signalPending d = (.ok d.pending, {d with pending := false}) := by
  simp [service, h]

/-- An arrival on the poll tick is visible immediately. Polling again without another
arrival sees a cleared latch. All previous unconsumed notifications count as one. -/
theorem poll_twice (w : World) (a : Bool) (tail : List Tick)
    (en : w.signalsEnabled = true) (sc : w.schedule = ⟨a, none⟩ :: {} :: tail) :
    (handle .signalPending w).1 = .ok (w.pending || a) ∧
    (handle .signalPending (handle .signalPending w).2).1 = .ok false := by
  simp [handle, respond, service, sc, en]

/-- A failed request exposes the host state returned at the point of failure. The
continuation cannot discard prior writes, retry the request, or perform further effects. -/
theorem failed_request_keeps_world {α : Type} (q : Request) (k : Reply q → Tree α)
    (site : Option Nat) (w after : World) (msg : String)
    (h : handle q w = (.error msg, after)) :
    run handle (.ask q k site) w = (.error (locatedError q site msg), after) := by
  simp [run, h]

end Risp.HostEffects
