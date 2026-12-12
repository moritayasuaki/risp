import EditorConsole
import Lean.Elab.Term

/-!
Compare the complete Rust console adapter against a rendering of the editor's
proved effect policy. This checks the source of the adapter. It trusts Rust
compilation, the host method implementations and the defaults in HostIo.
In particular, next_line delegates to read_line and the remaining inherited
methods must reject requests without performing host actions.
-/
namespace Risp.EditorConsole.Source
open IOEffects

/-- The one console effect implemented by a trait default consumes stdin
through the same read_line capability. -/
def method : Effect → Effect
  | .nextLine => .readLine
  | op => op

def direct : List Effect := console.filter (· != .nextLine)

theorem direct_methods : direct =
    [.print, .eprint, .readLine, .readStdinBytes, .writeStdoutBytes, .writeStderrBytes] := by
  decide +kernel

theorem method_iff (q : Request) : method q.effect ∈ direct ↔ permits q = true := by
  rw [permits_iff]
  cases q.effect <;> decide +kernel

private def declaration (name params result body : String) : List String :=
  ["    fn " ++ name ++ "(&mut self" ++ params ++ ") -> io::Result<" ++ result ++ "> {",
  "        " ++ body, "    }"]

/-- Signatures are fixed by HostIo. The method called on ProcessHost always
has the same name as the method on Console. -/
def renderForward (op : Effect) : List String :=
  let (name, params, result, arg) := match op with
    | .print | .eprint => (op.name, ", text: &str", "()", "text")
    | .readLine => ("read_line", "", "String", "")
    | .readStdinBytes => ("read_stdin_bytes", ", max: &u32", "Vec<u8>", "max")
    | .writeStdoutBytes => ("write_stdout_bytes", ", bytes: &[u8]", "()", "bytes")
    | .writeStderrBytes => ("write_stderr_bytes", ", bytes: &[u8]", "()", "bytes")
    | _ => ("", "", "", "")
  declaration name params result ("self.0." ++ name ++ "(" ++ arg ++ ")")

private def refusal (rustName name params result : String) : List String :=
  declaration rustName params result ("Err(denied(\"" ++ name ++ "\"))")

private def explicitDenials : List String :=
  let status := "(u32, (String, String))"
  refusal "read_file" Effect.readFile.name ", _: &str" "String" ++
  refusal "write_file" Effect.writeFile.name ", _: &str, _: &str" "()" ++
  refusal "signal_pending" Effect.signalPending.name "" "bool" ++
  refusal "env_get" Effect.envGet.name ", _: &str" "Option<String>" ++
  refusal "run_process" Effect.runProcess.name ", _: &str, _: &[String]" status ++
  refusal "http_transport" "http-transport" ", _: &[String]" status ++
  refusal "sqlite_transport" "sqlite-transport" ", _: &[String], _: &str" status

def renderLines : List String :=
  ["//! The editor's default authority is limited to its own three pipes.",
   "//! No guest name or argument can select a different host.",
   "use crate::{HostIo, ProcessHost};", "use risp_grants::denied;", "use std::io;", "",
   "pub(super) struct Console<'a>(pub(super) &'a mut ProcessHost);", "",
   "impl HostIo for Console<'_> {"] ++
  direct.flatMap renderForward ++
  ["", "    // All other optional HostIo defaults report Unsupported. Deny service",
   "    // transports directly so they never use the subprocess fallback."] ++
  explicitDenials ++ ["}", ""]

/-- Reflect every line including indentation, comments and final newline.
The source read and lossless reflection into literals are trusted. -/
elab "editorAdapterLines" : term => do
  let src := include_str "../src/repl/console.rs"
  let lines := src.splitOn "\n"
  unless String.intercalate "\n" lines == src do
    throwError "lossy console source reflection"
  return Lean.toExpr lines

def sourceLines : List String := editorAdapterLines
def render := String.intercalate "\n" renderLines
def source := String.intercalate "\n" sourceLines

set_option maxRecDepth 50000 in
set_option maxHeartbeats 2000000 in
theorem adapter_lines : sourceLines = renderLines := by
  unfold renderLines
  rw [direct_methods]
  cbv

/-- No extra methods, alternate bodies or trailing Rust code in this module. -/
theorem adapter_bytes : source.toUTF8 = render.toUTF8 :=
  congrArg (fun ls => (String.intercalate "\n" ls).toUTF8) adapter_lines

end Risp.EditorConsole.Source
