import IOCompiler

/-! The native emitter lowers a direct tail call to an update of its argument
tuple followed by a jump to the loop header. Other calls keep their ordinary
dispatch, including calls inside the expressions that compute the next tuple. -/
namespace Risp.IOTailLoop
open IOEffects IOCompiler

def tailTarget (name : String) : Plan → Bool
  | .letArg _ next => tailTarget name next
  | .call target => name == target
  | _ => false

def tailCalls (name : String) : Rust → Bool
  | .invoke p => tailTarget name p
  | .branch _ y n => tailCalls name y || tailCalls name n
  | .block b | .bind _ _ _ b | .dropThen _ b => tailCalls name b
  | _ => false

inductive Exit where
  | returned (value : Val)
  | again (args : List Val)

private def finish (t : Tree Val) : Tree Exit := t.bind (fun v => .done (.returned v))

private def resume (next : List Val → Tree Val) : Exit → Tree Val
  | .returned v => .done v
  | .again vs => next vs

private theorem finish_resume (t : Tree Val) (next : List Val → Tree Val) :
    (finish t).bind (resume next) = t := by simp [finish, Tree.bind_assoc, resume]

private def planStep (name : String) (d : Dispatch) (env : Env) : Plan → List Val → Tree Exit
  | .letArg rhs next, args =>
    (execRust d env rhs).bind fun v => planStep name d env next (v :: args)
  | .call n, args =>
    if n = name then .done (.again args.reverse) else finish (d n args.reverse)
  | p, args => finish (execPlan d env p args)

/-- Within one trip around the loop, only the selected branch and the last
expression of a block inherit the tail position. -/
def step (name : String) (d : Dispatch) (env : Env) : Rust → Tree Exit
  | .invoke p => planStep name d env p []
  | .branch c y n =>
    (execRust d env c).bind fun v => match v with
      | .boolean true => step name d env y
      | .boolean false => step name d env n
      | _ => .failed "condition is not Bool"
  | .block x => step name d env x
  | .bind i _ x rest => (execRust d env x).bind fun v => step name d ((i,v)::env) rest
  | .dropThen x rest => (execRust d env x).bind fun _ => step name d env rest
  | e => finish (execRust d env e)

private theorem plan_correct (name : String) (d : Dispatch) (env : Env)
    (p : Plan) (args : List Val) :
    (planStep name d env p args).bind (resume (d name)) = execPlan d env p args := by
  cases p with
  | letArg x next =>
    simp [planStep, Tree.bind_assoc, execPlan, plan_correct name d env next]
  | call n =>
    by_cases h : n = name
    · subst n; simp [planStep, resume, execPlan]
    · simp [planStep, h, finish_resume, execPlan]
  | _ => exact finish_resume .. 

theorem step_correct (name : String) (d : Dispatch) (env : Env) (e : Rust) :
    (step name d env e).bind (resume (d name)) = execRust d env e := by
  cases e with
  | invoke p => exact plan_correct ..
  | block x => exact step_correct name d env x
  | bind i ty x rest | dropThen x rest =>
    simp [step, Tree.bind_assoc, execRust, step_correct name d _ rest]
  | branch c y n =>
    simp only [step, Tree.bind_assoc, execRust]
    congr 1
    funext v
    cases v with
    | boolean b => cases b <;> simp [choose, step_correct name d env y, step_correct name d env n]
    | _ => rfl
  | _ => exact finish_resume ..

/-- Each restart consumes the same abstract call-depth unit as the self call.
A restart installs a fresh parameter environment from the fully evaluated tuple. -/
def loopNative (enabled : String → Bool) (p : TargetProgram) : Nat → Dispatch
  | 0, _, _ => .cutoff
  | depth+1, name, vs => match p name with
    | none => .failed "unknown function"
    | some f =>
      if f.params.length == vs.length then
        let d := loopNative enabled p depth
        let env := f.params.zip vs
        if enabled name && tailCalls name f.body then
          (step name d env f.body).bind (resume (d name))
        else execRust d env f.body
      else .failed "wrong arity"

/-- Reusing the frame preserves the full request tree, including nested calls,
errors, divergent prefixes, and replies selected by the host. -/
theorem loop_correct (enabled : String → Bool) (p : TargetProgram) (depth : Nat) :
    loopNative enabled p depth = native p depth := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    funext name vs
    cases h : p name with
    | none => simp [loopNative, native, h]
    | some f => simp [loopNative, native, h, ih, step_correct]

end Risp.IOTailLoop
