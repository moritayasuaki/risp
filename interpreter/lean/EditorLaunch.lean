import IOReader
import Lean.Elab.Term

/-! The controller builds ordered strings of host requests. Embed its syntax
from the real file with the project reader, then interpret the small fragment
reachable from the launch and completion actions. The kernel checks the
results for the reflected trees. The reader and reflection step are trusted. -/

namespace Risp.EditorLaunch
open IOReader

private def quoteTrees (ts : List Lean.Expr) :=
  ts.foldr (fun t rest => Lean.mkApp3 (Lean.mkConst ``List.cons [.zero]) (Lean.mkConst ``Tree) t rest)
    (Lean.mkApp (Lean.mkConst ``List.nil [.zero]) (Lean.mkConst ``Tree))


private def quoteTree : Tree → Lean.Expr
  | .atom s pos => Lean.mkApp2 (Lean.mkConst ``Tree.atom) (Lean.toExpr s) (Lean.toExpr pos)
  | .text s pos => Lean.mkApp2 (Lean.mkConst ``Tree.text) (Lean.toExpr s) (Lean.toExpr pos)
  | .group ts pos => Lean.mkApp2 (Lean.mkConst ``Tree.group)
      (quoteTrees (ts.map quoteTree)) (Lean.toExpr pos)

elab "editorSourceTrees" : term => do
  let source := include_str "../editor/editor.risp"
  let .ok ts := IOReader.readString source true | throwError "invalid controller source"
  return quoteTrees (ts.map quoteTree)

def image : List Tree := editorSourceTrees

private inductive Val where
  | flag (b : Bool)
  | text (s : String)
  | requests (xs : List String)

private abbrev Env := List (String × Val)

private def bindParams : List Tree → List Val → Option Env
  | [], [] => some []
  | .group [.atom name _, _] _ :: ps, v :: vs => do
    return (name, v) :: (← bindParams ps vs)
  | _, _ => none

private def bodyOf (name : String) (program : List Tree) : Option (List Tree × Tree) :=
  program.findSome? fun
    | .group [.atom "def" _, .atom f _, .group [] _, .group ps _, _, body] _ =>
      if f == name then some (ps, body) else none
    | _ => none

private def textOf : Val → Option String
  | .text s => some s
  | _ => none

/-- Pure first-order fragment needed by run-requests and the session status
actions. Unsupported expressions and malformed calls cannot certify a route. -/
private def eval (program : List Tree) : Nat → Env → Tree → Option Val
  | 0, _, _ => none
  | _ + 1, _, .text s _ => some (.text s)
  | _ + 1, _, .atom "#t" _ => some (.flag true)
  | _ + 1, _, .atom "#f" _ => some (.flag false)
  | _ + 1, env, .atom name _ => env.lookup name
  | n + 1, env, .group (.atom op _ :: args) _ => do
    let run := eval program n env
    match op, args with
    | "if", [test, yes, no] =>
      let .flag b ← run test | none
      run (if b then yes else no)
    | "string-equal", [x, y] =>
      let .text a ← run x | none
      let .text b ← run y | none
      return .flag (a == b)
    | "list", .atom "String" _ :: xs =>
      return .requests (← xs.mapM (fun t => run t >>= textOf))
    | "list-push", [xs, x] =>
      let .requests commands ← run xs | none
      let .text request ← run x | none
      return .requests (commands ++ [request])
    | "begin", [last] => run last
    | "begin", .group [.atom "let" _, .atom key _, value] _ :: rest =>
      let v ← run value
      eval program n ((key,v) :: env) (.group (.atom "begin" 0 :: rest) 0)
    | _, _ =>
      let (ps, body) ← bodyOf op program
      let values ← args.mapM run
      let locals ← bindParams ps values
      eval program n locals body
  | _ + 1, _, .group _ _ => none

/-- Invoke editor-action on the reflected program. A missing route is
distinguished from a valid empty list of commands. -/
def requests (action : String) (dirty running inputOpen : Bool) : Option (List String) := do
  let (ps, body) ← bodyOf "editor-action" image
  let env ← bindParams ps [.text action, .flag dirty, .flag running, .flag inputOpen]
  let .requests commands ← eval image 40 env body | none
  return commands

def runRequests (full running : Bool) : List String :=
  (if full then ["confirm-access"] else []) ++
  (if running then ["stop-session"] else []) ++
  ["clear-interactions", if full then "start-full-session" else "start-session"]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem run_requests (dirty running inputOpen : Bool) :
    requests "run" dirty running inputOpen = some (runRequests false running) := by
  cases dirty <;> cases running <;> cases inputOpen <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem full_requests (dirty running inputOpen : Bool) :
    requests "run-full" dirty running inputOpen = some (runRequests true running) := by
  cases dirty <;> cases running <;> cases inputOpen <;> decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem failed_requests (dirty running inputOpen : Bool) :
    requests "failed" dirty running inputOpen = some ["status-failed"] := by
  cases dirty <;> cases running <;> cases inputOpen <;> decide +kernel

/-- The notification path cannot start an interactive worker. The commands
for Check and a changed draft may schedule restricted inspection separately. -/
def notification (event : String) (running : Bool) : List String :=
  match event with
  | "started" => ["status-running", "focus-input"]
  | "stopped" => ["status-stopped"]
  | "stop" => if running then ["stop-session","status-stopped"] else []
  | "exited" => ["status-ended"]
  | "check" => ["start-review"]
  | "changed" => ["refresh-review","refresh-title"]
  | _ => []

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem notification_requests (dirty running inputOpen : Bool) :
    ["started", "stopped", "stop", "exited", "check", "changed"].all
      (fun event => requests event dirty running inputOpen == some (notification event running)) = true := by
  cases dirty <;> cases running <;> cases inputOpen <;> decide +kernel

inductive Mode where
  | restricted
  | full
  deriving DecidableEq, Repr

/-- Model the interactive launches requested by desktop.rs. Each invocation
starts unapproved. The dialog must succeed on the same draft. A successful
confirmation is consumed by start-full-session, and a refused command stops
the list. This projects out non-launch actions and any early host errors. -/
def execute (canConfirm : Bool) : Bool → List String → List Mode
  | _, [] => []
  | approved, cmd :: rest =>
    if cmd == "confirm-access" then
      if canConfirm then execute canConfirm true rest else []
    else if cmd == "start-full-session" then
      if approved then .full :: execute canConfirm false rest else []
    else if cmd == "start-session" then
      .restricted :: execute canConfirm approved rest
    else execute canConfirm approved rest

/-- Even an arbitrary command list cannot authorize Full Access when the
native dialog guard fails. A forged launch request is rejected. -/
theorem denied (commands : List String) : Mode.full ∉ execute false false commands := by
  induction commands with
  | nil => simp [execute]
  | cons cmd rest ih =>
    rw [execute]
    repeat' split
    all_goals simp_all

/-- The guard tests the event, the result of the confirmation dialog and
whether the draft still equals the one shown for confirmation. -/
def launches (action : String) (dirty running inputOpen confirmed unchanged : Bool) : List Mode :=
  execute (action == "run-full" && confirmed && unchanged) false
    ((requests action dirty running inputOpen).getD [])

theorem full_requires_confirmation (action : String)
    (dirty running inputOpen confirmed unchanged : Bool)
    (observed : Mode.full ∈ launches action dirty running inputOpen confirmed unchanged) :
    action = "run-full" ∧ confirmed = true ∧ unchanged = true := by
  unfold launches at observed
  cases guard : (action == "run-full" && confirmed && unchanged) with
  | false => rw [guard] at observed; exact absurd observed (denied _)
  | true => simpa [and_assoc] using guard

theorem run (dirty running inputOpen confirmed unchanged : Bool) :
    launches "run" dirty running inputOpen confirmed unchanged = [.restricted] := by
  rw [launches, run_requests]
  cases running <;> rfl

theorem full (dirty running inputOpen confirmed unchanged : Bool) :
    launches "run-full" dirty running inputOpen confirmed unchanged =
      (if confirmed && unchanged then [.full] else []) := by
  rw [launches, full_requests]
  cases running <;> cases confirmed <;> cases unchanged <;> rfl

theorem failed (dirty running inputOpen confirmed unchanged : Bool) :
    launches "failed" dirty running inputOpen confirmed unchanged = [] := by
  rw [launches, failed_requests]
  rfl

theorem notification_no_launch (event : String)
    (relevant : event ∈ ["started", "stopped", "stop", "exited", "check", "changed"])
    (dirty running inputOpen confirmed unchanged : Bool) :
    launches event dirty running inputOpen confirmed unchanged = [] := by
  have eq := List.all_eq_true.mp (notification_requests dirty running inputOpen) event relevant
  rw [launches, beq_iff_eq.mp eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at relevant
  rcases relevant with rfl | rfl | rfl | rfl | rfl | rfl <;> cases running <;> rfl

/-- The failed event after a restricted launch has no commands that would
rerun the draft. Neither the previous session nor an old dialog result matters. -/
theorem run_then_failure (dirty running inputOpen confirmed unchanged : Bool)
    (dirty' running' inputOpen' confirmed' unchanged' : Bool) :
    launches "run" dirty running inputOpen confirmed unchanged ++
      launches "failed" dirty' running' inputOpen' confirmed' unchanged' = [.restricted] := by
  rw [run, failed, List.append_nil]

end Risp.EditorLaunch
