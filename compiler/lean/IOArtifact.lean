import IOWrapper
import IOFront
import IORows
import IOCEK
import IOTailLoop

/-! Translation validation from original UTF-8 source and the entire emitted Rust
translation unit. Only the renderer gives meaning to Rust bytes accepted here.
It prints the target IR executed by IOCompiler.native, including left-to-right
operand temporaries, host method names, locations, and short-circuiting '?'. -/
namespace Risp.IOArtifact
open IOCompiler (Val Rust Plan Method ScalarOp Program TargetProgram)
open IOFront (Module Ty ABI)
open IOEffects (Handler run)

private def rustString (s : String) : String := Id.run do
  let mut out := "\""
  for c in s.toList do
    out := out ++ match c with
      | '"' => "\\\""
      | '\\' => "\\\\"
      | '\n' => "\\n"
      | '\r' => "\\r"
      | '\t' => "\\t"
      | c => if ' ' ≤ c && c ≤ '~' then String.singleton c
             else "\\u{" ++ String.ofList (Nat.toDigits 16 c.toNat) ++ "}"
  return out ++ "\""

private def literal : Val → Except String String
  | .unit => pure "()"
  | .str s => pure ("String::from(" ++ rustString s ++ ")")
  | .strings xs => pure ("vec![" ++ ", ".intercalate (xs.map fun s => "String::from(" ++ rustString s ++ ")") ++ "]")
  | .bytes xs => pure ("Vec::<u8>::from([" ++ ", ".intercalate (xs.map (fun b => toString b.toNat)) ++ "])")
  | .words xs => pure ("vec![" ++ ", ".intercalate (xs.map (fun w => s!"{w.toNat}u32")) ++ "]")
  | .commands xs =>
    pure ("vec![" ++ ", ".intercalate (xs.map fun cmd =>
      "vec![" ++ ", ".intercalate (cmd.map fun s => "String::from(" ++ rustString s ++ ")") ++ "]") ++ "]")
  | .signed n => pure (s!"{n.toInt}i64")
  | .envMap xs => do
    unless (xs.map Prod.fst).Pairwise (· < ·) do throw "portable map keys must be strictly increasing"
    return "std::collections::BTreeMap::from([" ++ ", ".intercalate (xs.map fun (k,v) =>
      "(String::from(" ++ rustString k ++ "), String::from(" ++ rustString v ++ "))") ++ "])"
  | .word n => pure (s!"{n.toNat}u32")
  | .boolean b => pure (toString b)
  | .pair a b => return "(" ++ (← literal a) ++ ", " ++ (← literal b) ++ ")"
  | .fnVal _ | .closed .. => throw "function values cannot be embedded as portable literals"

private def methodNames : Method → String × String
  | .stdout => ("print","print")
  | .stderr => ("eprint","eprint")
  | .readLine => ("read_line","read-line")
  | .nextLine => ("next_line","next-line")
  | .readFile => ("read_file","read-file")
  | .writeFile => ("write_file","write-file")
  | .takeSignal => ("signal_pending","signal-pending")
  | .listDir => ("list_dir","list-dir")
  | .envGet => ("env_get","env-get")
  | .runProcess => ("run_process","run-process")
  | .copyFile => ("copy_file","copy-file")
  | .renamePath => ("rename_path","rename-path")
  | .removeFile => ("remove_file","remove-file")
  | .makeDir => ("make_dir","make-dir")
  | .removeDir => ("remove_dir","remove-dir")
  | .glob => ("glob","glob")
  | .readFileBytes => ("read_file_bytes","read-file-bytes")
  | .writeFileBytes => ("write_file_bytes","write-file-bytes")
  | .readStdinBytes => ("read_stdin_bytes","read-stdin-bytes")
  | .writeStdoutBytes => ("write_stdout_bytes","write-stdout-bytes")
  | .writeStderrBytes => ("write_stderr_bytes","write-stderr-bytes")
  | .runPipeline => ("run_pipeline","run-pipeline")
  | .pipelineBytes => ("pipeline_bytes","pipeline-bytes")
  | .fileInfo => ("file_info","file-info")
  | .unixTime => ("unix_time","unix-time")
  | .sleepMs => ("sleep_ms","sleep-ms")
  | .appendFile => ("append_file","append-file")
  | .tempFile => ("temp_file","temp-file")
  | .runProcessWith => ("run_process_with","run-process-with")
  | .replaceCopy => ("replace_copy","replace-copy")
  | .pathWithin => ("path_within","path-within")

private inductive ArgMode where
  | host | inspect | move
  deriving DecidableEq

private def argMode : Plan → ArgMode
  | .letArg _ next => argMode next
  | .host .. => .host
  | .scalar _ => .inspect
  | .call _ | .indirect | .close .. => .move

private def scalarText (op : ScalarOp) (args : List String) : String :=
  let block (body : String) :=
    let bindings := args.zipIdx.map fun (a,i) => s!"let a{i} = {a}; "
    "{ " ++ String.join bindings ++ body ++ " }"
  match op with
  | .add => "add32(" ++ ", ".intercalate args ++ ")"
  | .isZero => "is_zero(" ++ ", ".intercalate args ++ ")"
  | .contains => block "a0.contains(a1.as_str())"
  | .strEq => block "a0 == a1"
  | .concat => block "a0 + a1.as_str()"
  | .formatWord => block "a0.to_string()"
  | .signedGe => "numbers::i64_ge(" ++ ", ".intercalate args ++ ")"

private abbrev Emit := StateT Nat (Except String)
private abbrev Names := String → Option Nat

/-- Resolve the global identity first, then append the type arguments printed by
the source checker in the caller's generic scope. User names cannot contain `:`. -/
def rustItem (names : String → Option Nat) (item : String) : Except String String := do
  let name := IOFront.itemBase item
  let some id := names name | throw s!"unresolved global {name}"
  return s!"g{id}" ++ (item.drop name.length).toString

private def callText (abi : ABI) (target : String) (args : List String) : String :=
  target ++ "(" ++ abi.params args "host" ++ ")" ++ (if abi.usesHost then "?" else "")

private structure RenderContext where
  abi : ABI
  names : Names
  definitions : Module
  locals : List (Nat × Ty)
  hostReceiver : String

private def fieldTy : Ty → List Nat → Option Ty
  | t, [] => some t
  | .pair a _, 0::rest => fieldTy a rest
  | .pair _ b, 1::rest => fieldTy b rest
  | _, _ => none

private def RenderContext.place (ctx : RenderContext) (id : Nat) (fields : List Nat)
    (inspect := false) : Except String String := do
  let value := s!"x{id}" ++ String.join (fields.map fun i => s!".{i}")
  if !ctx.abi.usesClosures && !inspect then return value
  let some ty := (ctx.locals.lookup id).bind (fieldTy · fields) | throw "unknown place in target"
  let clone := (inspect && !ty.copyable) || (ctx.abi.usesClosures && ty.copyable && !ty.portable)
  return if clone then value ++ ".clone()" else value

/-- A closure's initializer evaluates the saved places in parameter order. The
Rust closure keeps these values and passes an owned copy to the lifted body on
each invocation. Its explicit parameters and the current host follow them. -/
private def RenderContext.closure (ctx : RenderContext) (name ty : String) (saved : List String) (i : Nat) :
    Except String String := do
  let some id := ctx.names name | throw "missing closure target"
  let some f := ctx.definitions.find? (·.name == name) | throw "missing closure signature"
  let m := saved.length
  unless ctx.abi.usesClosures && m != 0 && m == f.captureCount && !f.isPublic do throw "invalid closure environment"
  let args := f.params.drop m
  unless ty == (Ty.fnTy args f.result).rust ctx.abi do throw "closure signature mismatch"
  let bindings := saved.zipIdx.map fun (value,j) => s!"let c{j} = {value}; "
  let explicit := (List.range args.length).map (fun j => s!"a{j}")
  let copied := (List.range m).map (fun j => s!"c{j}.clone()")
  let params := ctx.abi.params explicit "host"
  let actual := ctx.abi.params (copied ++ explicit) "host"
  return "{ " ++ String.join bindings ++
    s!"let tmp{i}: {ty} = std::rc::Rc::new(move |{params}| g{id}({actual})); tmp{i}" ++ " }"

private def rustTuple (items : List String) : String :=
  if items.isEmpty then "()" else "(" ++ ", ".intercalate items ++ ",)"

mutual
private def render (ctx : RenderContext) (tail : Option String) : Rust → Emit String
  | .lit (.envMap []) => pure "{ let xs: std::collections::BTreeMap<String, String> = std::collections::BTreeMap::new(); xs }"
  | .lit (.words xs) => do return "{ let xs: Vec<u32> = " ++ (← literal (.words xs)) ++ "; xs }"
  | .lit (.commands xs) => do
    let items ← xs.mapM fun cmd => do
      return "{ let xs: Vec<String> = " ++ (← literal (.strings cmd)) ++ "; xs }"
    return "{ let xs: Vec<Vec<String>> = vec![" ++ ", ".intercalate items ++ "]; xs }"
  | .lit (.strings xs) => do return "{ let xs: Vec<String> = " ++ (← literal (.strings xs)) ++ "; xs }"
  | .lit v => StateT.lift (literal v)
  | .fnVal n ty => do
    let target ← StateT.lift (rustItem ctx.names n)
    let i ← get
    set (i+1)
    let item := if ctx.abi.usesClosures then s!"std::rc::Rc::new({target})" else target
    return "{ " ++ s!"let tmp{i}: {ty} = {item}; tmp{i}" ++ " }"
  | .place id path => StateT.lift (ctx.place id path)
  | .pair a b => do return "(" ++ (← render ctx none a) ++ ", " ++ (← render ctx none b) ++ ")"
  | .branch c a b => do
    return "if (" ++ (← render ctx none c) ++ ") { " ++ (← render ctx tail a) ++ " } else { " ++
      (← render ctx tail b) ++ " }"
  | .block b => do return "{\n    " ++ (← render ctx tail b) ++ "\n}"
  | .bind id ty rhs rest => do
    return s!"let x{id}: {ty} = " ++ (← render ctx none rhs) ++ ";\n    " ++ (← render ctx tail rest)
  | .dropThen rhs rest => do
    return "std::mem::drop(" ++ (← render ctx none rhs) ++ ");\n    " ++ (← render ctx tail rest)
  | .invoke p => renderPlan ctx tail (argMode p) p "" []

private def renderPlan (ctx : RenderContext) (tail : Option String) (mode : ArgMode) : Plan → String → List String → Emit String
  | .letArg rhs next, bindings, revArgs => do
    let value ← match mode, rhs with
      | .inspect, .place id fields => StateT.lift (ctx.place id fields true)
      | _, _ => render ctx none rhs
    if mode == .host then
      let i ← get
      set (i+1)
      renderPlan ctx tail mode next (bindings ++ s!"let tmp{i} = {value}; ") (s!"&tmp{i}" :: revArgs)
    else renderPlan ctx tail mode next bindings (value :: revArgs)
  | .scalar op,_,revArgs => pure (scalarText op revArgs.reverse)
  | .host method off,bindings,revArgs => do
    let (rustName,op) := methodNames method
    let inner := ctx.hostReceiver ++ "." ++ rustName ++ "(" ++ ", ".intercalate revArgs.reverse ++ ")"
    let optional := method == .nextLine || method == .envGet
    let call := if off.recover then
      "risp_host::outcome(" ++ inner ++ (if optional then ".map(risp_line_pair)" else "") ++ ")"
    else
      let checked := "risp_io(" ++ inner ++ ", \"" ++ op ++ "\", " ++ toString off.offset ++ ")?"
      if optional then "risp_line_pair(" ++ checked ++ ")" else checked
    return if bindings.isEmpty then call else "{ " ++ bindings ++ call ++ " }"
  | .call n,_,revArgs => do
    if tail == some n then return "{ next = " ++ rustTuple revArgs.reverse ++ "; continue 'recur }"
    return callText ctx.abi (← StateT.lift (rustItem ctx.names n)) revArgs.reverse
  | .close n ty,_,revArgs => do
    let code ← StateT.lift (ctx.closure n ty revArgs.reverse (← get))
    modify (·+1)
    return code
  | .indirect,_,revArgs => do
    let fn :: args := revArgs.reverse | throw "indirect call missing function operand"
    return callText ctx.abi ("(" ++ fn ++ ")") args
end

/-- Render a target expression whose free variables are locals. Unresolved globals
are rejected, just as they are when rendering a complete function. -/
def renderLocal (abi : ABI) (locals : List (Nat × Ty)) (body : Rust) : Except String String :=
  (render ⟨abi, fun _ => none, [], locals, "host"⟩ none body).run' 0

/-- Ordinary expressions in a CPS module share the global table, host context,
closure environments and temporary counter with the surrounding control code. -/
def renderControlOperand (abi : ABI) (m : Module) (names : String → Option Nat)
    (locals : List (Nat × Ty)) (body : Rust) :
    StateT Nat (Except String) String :=
  render ⟨abi, names, m, locals, "host.io"⟩ none body

def prelude := include_str "scalar-prelude.rs"
def pathGlob := include_str "../../kernel/src/path_glob.rs"
def pipeline := include_str "../../kernel/src/process_pipeline.rs"
def everydayIO := include_str "../../kernel/src/everyday_io.rs"
def hostIO := include_str "../../kernel/src/host_io.rs"
def ioSupport := include_str "../src/io.in"
def hostReturn := include_str "../src/host.in"
def numberSupport := include_str "../../kernel/src/numbers.rs"
def numberHostReturn := include_str "../src/numeric-host.in"
def collectionHostReturn := include_str "../src/collection-host.in"
def processHost := include_str "../src/process.in"

private def processSetup (m : Module) (entry : String) : String :=
  processHost ++ (if (IORows.infer m.decls entry).contains .runPipeline then "" else
    "    host.allow_stdin_read_ahead();\n")

private def mainText : String :=
  "\nfn main() {\n    if let Err(error) = run() {\n        use std::io::Write;\n        let mut line = error.to_string().into_bytes();\n        line.push(b'\\n');\n        let mut err = std::io::stderr().lock();\n        let _ = err.write_all(&line).and_then(|()| err.flush());\n        std::process::exit(1);\n    }\n}\n"

def program (m : Module) : Program := fun n => m.decls.lookup n

/-- Rust assigns global numbers by body byte offset, including lifted functions,
then emits the definitions in lexicographic order of their symbols. -/
private def globalNames (m : Module) : Names :=
  let byOffset := m.mergeSort (fun a b => a.bodyOffset ≤ b.bodyOffset)
  fun n => byOffset.findIdx? (·.name == n)

private def definition (m : Module) (abi : ABI) (names : Names) (p : TargetProgram) (f : IOFront.Definition) : Emit String := do
  let some id := names f.name | throw "unresolved definition"
  let some d := p f.name | throw "missing target definition"
  unless d.params.length == f.params.length do throw "target arity mismatch"
  let args := (d.params.zip f.params).map fun (i,t) => s!"x{i}: {t.rust abi}"
  let ps := abi.params args "host: &mut dyn HostIo"
  let looped := abi.usesHost && IOTailLoop.tailCalls f.name d.body
  let tail := if looped then some f.name else none
  let body ← render ⟨abi, names, m, d.params.zip f.params ++ f.locals, "host"⟩ tail d.body
  let value := if abi.usesHost then "Ok(" ++ body ++ ")" else body
  let params := rustTuple (d.params.map fun i => s!"x{i}")
  let value := if looped then "let mut next = " ++ params ++ ";\n    'recur: loop { let " ++
    params ++ " = next; break 'recur " ++ value ++ "; }" else value
  return s!"\nfn g{id}({ps}) -> {abi.result (f.result.rust abi)} " ++ "{\n    " ++ value ++ "\n}\n"

inductive Artifact where
  | module
  | call (name : String) (args : List Val)
  | script
  deriving Repr

inductive ScriptParams where
  | vector
  | fixed (count : Nat)

private structure ScriptEntry where
  params : ScriptParams
  returnsStatus : Bool

private def scriptEntry (m : Module) : Except String ScriptEntry := do
  let some f := m.find? (fun f => f.isPublic && f.name == "main") | throw "script needs a public main"
  unless f.generics.isEmpty do throw "script main must be monomorphic"
  let status := f.result == .word
  unless f.result == .unit || status do throw "script main must return Unit or U32"
  if f.params == [.strings] then return ⟨.vector,status⟩
  unless f.params.all (· == .str) do throw "script arguments must be strings"
  return ⟨.fixed f.params.length,status⟩

/-- On a script invocation the executable name has already been removed.
Any invalid UTF-8 argument or arity error occurs before main can perform I/O. -/
def scriptArguments (m : Module) (argv : List ByteArray) : Except String (List Val) := do
  let some words := argv.mapM String.fromUTF8? | throw "InterfaceError: arguments must be UTF-8"
  match (← scriptEntry m).params with
  | .vector => return [.strings words]
  | .fixed n =>
    unless words.length == n do
      throw s!"InterfaceError at byte 0: main expects {n} arguments, got {words.length}"
    return words.map Val.str

theorem script_args_portable {m argv args} (ok : scriptArguments m argv = .ok args) :
    ∀ v ∈ args, (Ty.ofVal v).isSome = true := by
  cases hw : argv.mapM String.fromUTF8? with
  | none => simp [scriptArguments,hw,throw] at ok
  | some words =>
    cases hp : scriptEntry m with
    | error e => simp [scriptArguments,hw,hp,bind,Except.bind] at ok
    | ok entry =>
      rcases entry with ⟨shape,status⟩
      cases shape with
      | vector =>
        simp [scriptArguments,hw,hp,bind,Except.bind,pure,Except.pure] at ok
        subst args
        simp [Ty.ofVal]
      | fixed n =>
        by_cases size : words.length = n
        · simp [scriptArguments,hw,hp,size,bind,Except.bind,pure,Except.pure] at ok
          subst args
          simp [Ty.ofVal]
        · simp [scriptArguments,hw,hp,size,bind,Except.bind,throw] at ok

def scriptWrapper (m : Module) (abi : ABI) (names : String → Option Nat)
    (startControl : String := "") : Except String String := do
  let entry ← scriptEntry m
  let some id := names "main" | throw "unresolved script entry"
  let readArgs := "    let args = std::env::args_os().skip(1).map(|arg| arg.into_string().map_err(|_|\n" ++
    "        std::io::Error::new(std::io::ErrorKind::InvalidInput, \"InterfaceError: arguments must be UTF-8\")))\n" ++
    "        .collect::<std::io::Result<Vec<String>>>()?;\n"
  let (bindings,actuals) := match entry.params with
    | .vector => ("",["args"])
    | .fixed n =>
      let arity := "    if args.len() != " ++ toString n ++ " {\n" ++
        "        return Err(std::io::Error::new(std::io::ErrorKind::InvalidInput,\n" ++
        "            format!(\"InterfaceError at byte 0: main expects " ++ toString n ++
        " arguments, got {}\", args.len())));\n    }\n"
      let vars := (List.range n).map fun i => s!"word{i}"
      let reads := vars.map fun v => s!"    let {v} = words.next().expect(\"checked arity\");\n"
      (arity ++ (if n == 0 then "" else "    let mut words = args.into_iter();\n") ++ String.join reads,vars)
  let call := callText abi s!"g{id}" actuals
  let finish := if entry.returnsStatus then "    Ok((" ++ call ++ ") as u8)\n"
    else "    " ++ call ++ ";\n    Ok(0)\n"
  return "\nfn run() -> std::io::Result<u8> {\n" ++ readArgs ++ (if abi.usesHost then processSetup m "main" else "") ++
    startControl ++ bindings ++ finish ++ "}\n" ++ include_str "../src/script-main.in"

private def wrapper (m : Module) (abi : ABI) (names : Names) (name : String) (args : List Val) :
    Except String String := do
  let _ ← m.checkEntry name args
  let some id := names name | throw "unresolved entry"
  let bindings ← args.zipIdx.mapM fun (v,i) => do return s!"    let h{i} = {← literal v};\n"
  let args := args.zipIdx.map fun (_,i) => s!"h{i}"
  let call := callText abi s!"g{id}" args
  let finish := if IOWrapper.suppress m name
    then "    " ++ call ++ ";\n    Ok(())\n}\n"
    else "    write_return(" ++ call ++ ")\n}\n"
  let setup := if abi.usesHost then processSetup m name else ""
  let usesLists := m.any fun f => f.listBody || f.result.usesList || f.params.any Ty.usesList
  return hostReturn ++ (if m.usesSigned then numberHostReturn else "") ++
    (if usesLists then collectionHostReturn else "") ++ "\nfn run() -> std::io::Result<()> {\n" ++ setup ++ String.join bindings ++ finish ++ mainText

private def renderModule (m : Module) (p : TargetProgram) (abi : ABI) (names : Names) : Except String String := do
  let ordered := m.mergeSort (fun a b => a.name ≤ b.name)
  let (defs,_) ← (ordered.mapM (definition m abi names p)).run 0
  let support := if abi.usesHost then
    "\nmod path_glob {\n" ++ pathGlob ++ "\n}\n" ++ "\nmod process_pipeline {\n" ++ pipeline ++ "\n}\n" ++
    "\nmod everyday_io {\n" ++ everydayIO ++ "\n}\n" ++ "\nmod risp_host {\n" ++ hostIO ++ "\n}\nuse risp_host::HostIo;\n" ++ ioSupport else ""
  let numbers := if m.usesSigned then "\nmod numbers {\n" ++ numberSupport ++ "\n}\n" else ""
  return prelude ++ numbers ++ support ++ String.join defs

def moduleABI (m : Module) : ABI :=
  let rows := IORows.infer m.decls
  ABI.ofFeatures (m.any (fun f => !(rows f.name).isEmpty)) m.hasClosures

def renderArtifact (m : Module) (p : TargetProgram) (artifact : Artifact) : Except String String := do
  let names := globalNames m
  let abi := moduleABI m
  match artifact with
  | .module => renderModule m p abi names
  | .script =>
    let entry ← scriptWrapper m abi names
    return (← renderModule m p abi names) ++ entry
  | .call name args =>
    let call ← wrapper m abi names name args
    return (← renderModule m p abi names) ++ call

/-- Every byte is compared, including runtime source, wrapper and trailing newline. -/
def check (bytes : ByteArray) (rust : String) (artifact : Artifact) : Except String Module := do
  let m ← IOFront.prepare bytes
  let expected ← renderArtifact m (IOCompiler.compileProgram (program m)) artifact
  unless expected = rust do throw "emitted Rust differs from the verified translation"
  return m

theorem checked {bytes rust artifact m} (ok : check bytes rust artifact = .ok m) :
    IOFront.prepare bytes = .ok m ∧
      renderArtifact m (IOCompiler.compileProgram (program m)) artifact = .ok rust := by
  cases prep : IOFront.prepare bytes with
  | error e => simp [check,prep,bind,Except.bind] at ok
  | ok m' =>
    cases code : renderArtifact m' (IOCompiler.compileProgram (program m')) artifact with
    | error e => simp [check,prep,code,bind,Except.bind] at ok
    | ok text =>
      by_cases eq : text = rust
      · simp [check,prep,code,eq,bind,Except.bind,pure,Except.pure] at ok
        subst m
        simp [code,eq]
      · simp [check,prep,code,eq,bind,Except.bind,throw] at ok

/-- Validated wrappers have portable inputs, including the leaves of nested pairs. -/
theorem checked_args_portable {bytes rust m name args}
    (ok : check bytes rust (.call name args) = .ok m) : ∀ v ∈ args, (Ty.ofVal v).isSome = true := by
  have rendered := (checked ok).2
  cases entry : m.checkEntry name args with
  | ok f => exact Module.checkEntry_args_portable entry
  | error reason => simp [renderArtifact, wrapper, entry, bind, Except.bind] at rendered

/-- An accepted standalone call ties the original source, the *entire* Rust
translation unit, and the interaction semantics of the rendered target. -/
theorem checked_call {bytes rust m name args} (ok : check bytes rust (.call name args) = .ok m)
    (depth : Nat) (h : Handler σ) (initial : σ) :
    IOFront.prepare bytes = .ok m ∧
    renderArtifact m (IOCompiler.compileProgram (program m)) (.call name args) = .ok rust ∧
    run h (IOCompiler.native (IOCompiler.compileProgram (program m)) depth name args) initial =
      run h (IOCEK.invoke (program m) depth name args) initial := by
  rw [IOCEK.invoke_eq_source]
  exact ⟨(checked ok).1,(checked ok).2,IOCompiler.run_equiv ..⟩

/-- Complete validated `run` wrapper, through serialization of a successful return
or attempted delivery of the primitive failure diagnostic. The final stream sink
may fail at any byte or at flush. -/
theorem checked_cli {bytes rust m name args} (ok : check bytes rust (.call name args) = .ok m)
    (depth : Nat) (h : Handler HostEffects.World) (w : HostEffects.World) (sink : IOWrapper.Sink) :
    IOFront.prepare bytes = .ok m ∧
    renderArtifact m (IOCompiler.compileProgram (program m)) (.call name args) = .ok rust ∧
    IOWrapper.nativeFinishWith sink (IOWrapper.suppress m name)
      (IOCompiler.Observation.observe h (IOCompiler.native (IOCompiler.compileProgram (program m)) depth name args) w) =
    IOWrapper.interpreterFinishWith sink (IOWrapper.suppress m name)
      (IOCompiler.Observation.observe h (IOCEK.invoke (program m) depth name args) w) :=
  ⟨(checked ok).1,(checked ok).2,IOWrapper.cli_equiv_with ..⟩

/-- Script return values become process exit statuses. U32 results are
truncated to one byte, and a failed diagnostic write preserves its post-state. -/
def scriptFinish (sink : IOWrapper.Sink) (r : IOCompiler.Observation.Report Val HostEffects.World) :
    IOWrapper.CLI :=
  match r.result with
  | none => ⟨none,r.state⟩
  | some (.error e) => IOWrapper.finishError sink e r.state
  | some (.ok .unit) => ⟨some 0,r.state⟩
  | some (.ok (.word n)) => ⟨some n.toUInt8.toNat,r.state⟩
  | some (.ok _) => IOWrapper.finishError sink "InterfaceError: script main must return Unit or U32" r.state

def scriptCLI (m : Module) (dispatch : IOCompiler.Dispatch) (argv : List ByteArray)
    (host : Handler HostEffects.World) (w : HostEffects.World) (sink : IOWrapper.Sink) : IOWrapper.CLI :=
  match scriptArguments m argv with
  | .error e => IOWrapper.finishError sink e w
  | .ok vs => scriptFinish sink (IOCompiler.Observation.observe host (dispatch "main" vs) w)

/-- An accepted runtime-argv wrapper can be reused with arbitrary argument
bytes. Both executions share the final exit status, streams, files and signals,
including malformed input, primitive errors and partial diagnostic writes. -/
theorem checked_script {bytes rust m} (ok : check bytes rust .script = .ok m)
    (depth : Nat) (argv : List ByteArray) (host : Handler HostEffects.World) (w : HostEffects.World)
    (sink : IOWrapper.Sink) :
    IOFront.prepare bytes = .ok m ∧
    renderArtifact m (IOCompiler.compileProgram (program m)) .script = .ok rust ∧
    scriptCLI m (IOCompiler.native (IOCompiler.compileProgram (program m)) depth) argv host w sink =
    scriptCLI m (IOCEK.invoke (program m) depth) argv host w sink := by
  refine ⟨(checked ok).1,(checked ok).2,?_⟩
  rw [IOCompiler.native_eq_source, IOCEK.invoke_eq_source]

/-- The same validated wrapper contract using the loop-header semantics of the
emitted direct self calls, including the newly computed argument tuple. -/
theorem checked_loop_script {bytes rust m} (ok : check bytes rust .script = .ok m)
    (depth : Nat) (argv : List ByteArray) (host : Handler HostEffects.World)
    (w : HostEffects.World) (sink : IOWrapper.Sink) :
    IOFront.prepare bytes = .ok m ∧
    renderArtifact m (IOCompiler.compileProgram (program m)) .script = .ok rust ∧
    scriptCLI m (IOTailLoop.loopNative (fun _ => (moduleABI m).usesHost)
      (IOCompiler.compileProgram (program m)) depth) argv host w sink =
    scriptCLI m (IOCEK.invoke (program m) depth) argv host w sink := by
  rw [IOTailLoop.loop_correct]
  exact checked_script ok depth argv host w sink

end Risp.IOArtifact
