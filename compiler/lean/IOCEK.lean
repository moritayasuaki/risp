import IOCompiler

/-! Task and operand stacks for the interpreter's immutable higher-order I/O
fragment. The top of each stack is the list head; Rust uses Vec::pop at the
other end. Environments erase ownership bookkeeping, which yields no host
requests. Calls use a fresh parameter frame and return one operand. -/
namespace Risp.IOCEK
open IOEffects IOCompiler

inductive Task where
  | eval (env : Env) (e : Expr)
  | pair
  | close (name : String) (argc : Nat)
  | branch (env : Env) (yes no : Expr)
  | bind (env : Env) (id : Nat) (rest : Expr)
  | discard (env : Env) (rest : Expr)
  | scalar (op : ScalarOp) (argc : Nat)
  | prim (op : Effect) (site : HostSite) (argc : Nat)
  | call (name : String) (argc : Nat)
  | invoke (argc : Nat)

private def arity : Args → Nat
  | .nil => 0
  | .cons _ tail => 1 + arity tail

/-- Push operand evaluations in reverse onto the task stack. -/
def pushArgs (env : Env) : Args → List Task → List Task
  | .nil, tail => tail
  | .cons e es, tail => .eval env e :: pushArgs env es tail

mutual
private def cost : Expr → Nat
  | .lit _ | .place .. | .fnVal .. => 1
  | .block b => 1 + cost b
  | .pair a b => 2 + cost a + cost b
  | .branch c a b => 2 + cost c + cost a + cost b
  | .bind _ _ a b | .dropThen a b => 2 + cost a + cost b
  | .scalar _ as | .host _ _ as | .call _ as | .close _ _ as => 2 + argsCost as
  | .invoke callee as => 2 + cost callee + argsCost as
private def argsCost : Args → Nat
  | .nil => 0
  | .cons a as => cost a + argsCost as
end

private def taskCost : Task → Nat
  | .eval _ e => cost e
  | .branch _ a b => 1 + cost a + cost b
  | .bind _ _ b | .discard _ b => 1 + cost b
  | .pair | .close .. | .scalar .. | .prim .. | .call .. | .invoke _ => 1

private def work : List Task → Nat
  | [] => 0
  | t::ts => taskCost t + work ts

private theorem work_args (env : Env) (as : Args) (tail : List Task) :
    work (pushArgs env as tail) = argsCost as + work tail := by
  cases as with
  | nil => simp [pushArgs,argsCost]
  | cons a as => simp only [pushArgs,work,taskCost,work_args env as,argsCost]; omega

/-- Rust splits its operand vector just before the last argc values. Here the
selected values are reversed to recover the same left-to-right argument list. -/
private def split (argc : Nat) (stack : List Val) (next : List Val → List Val → Tree α) : Tree α :=
  if argc ≤ stack.length then next ((stack.take argc).reverse) (stack.drop argc)
  else .failed "operand stack underflow"

def execute (d : Dispatch) (tasks : List Task) (stack : List Val) : Tree (List Val) :=
  match tasks with
  | [] => .done stack
  | .eval env e :: tail => match e with
    | .lit v => execute d tail (v::stack)
    | .fnVal name _ => execute d tail (.fnVal name :: stack)
    | .place id path => (lookup env id path).bind fun v => execute d tail (v::stack)
    | .pair a b => execute d (.eval env a :: .eval env b :: .pair :: tail) stack
    | .close name _ caps => execute d (pushArgs env caps (.close name (arity caps) :: tail)) stack
    | .branch c y n => execute d (.eval env c :: .branch env y n :: tail) stack
    | .block b => execute d (.eval env b :: tail) stack
    | .bind id _ rhs rest => execute d (.eval env rhs :: .bind env id rest :: tail) stack
    | .dropThen rhs rest => execute d (.eval env rhs :: .discard env rest :: tail) stack
    | .scalar op as => execute d (pushArgs env as (.scalar op (arity as) :: tail)) stack
    | .host op site as => execute d (pushArgs env as (.prim op site (arity as) :: tail)) stack
    | .call name as => execute d (pushArgs env as (.call name (arity as) :: tail)) stack
    | .invoke callee as => execute d (.eval env callee :: pushArgs env as (.invoke (arity as) :: tail)) stack
  | .pair :: tail => match stack with
    | right::left::rest => execute d tail (.pair left right :: rest)
    | _ => .failed "pair stack underflow"
  | .close name argc :: tail => split argc stack fun vs rest => execute d tail (packClosure name vs :: rest)
  | .branch env y n :: tail => match stack with
    | .boolean b :: rest => execute d (.eval env (if b then y else n) :: tail) rest
    | _ => .failed "condition is not Bool"
  | .bind env id body :: tail => match stack with
    | v :: rest => execute d (.eval ((id,v)::env) body :: tail) rest
    | [] => .failed "bind stack underflow"
  | .discard env body :: tail => match stack with
    | _ :: rest => execute d (.eval env body :: tail) rest
    | [] => .failed "drop stack underflow"
  | .scalar op argc :: tail => split argc stack fun args rest =>
    (evalScalar op args).bind fun v => execute d tail (v::rest)
  | .prim op site argc :: tail => split argc stack fun args rest =>
      (primitive site op args).bind fun v => execute d tail (v::rest)
  | .call name argc :: tail => split argc stack fun args rest =>
      (d name args).bind fun v => execute d tail (v::rest)
  | .invoke argc :: tail => split argc stack fun args rest =>
      match rest with
      | fn :: saved => (applyFn d fn args).bind fun v => execute d tail (v::saved)
      | _ => .failed "callee is not a function"
termination_by work tasks
decreasing_by
  all_goals simp_all [work_args,work,taskCost,cost]
  all_goals first | omega | split <;> omega

private theorem split_push (vs stack : List Val) (k : List Val → List Val → Tree α) :
    split vs.length (vs.reverse ++ stack) k = k vs stack := by
  simp [split]

/-- Successful argument traversal pushes exactly one operand per argument. -/
private theorem args_ext (d : Dispatch) (env : Env) (as : Args)
    (k l : List Val → Tree α) (eq : ∀ vs, vs.length = arity as → k vs = l vs) :
    (evalArgs d env as).bind k = (evalArgs d env as).bind l := by
  cases as with
  | nil => exact eq [] rfl
  | cons a tail =>
    simp only [evalArgs,Tree.bind_assoc,Tree.bind_done]
    congr 1
    funext x
    apply args_ext d env tail
    intro vs h
    exact eq (x::vs) (by simp [arity,h,Nat.add_comm])

mutual
/-- Loading one expression leaves exactly its result above the caller's operand
stack, with the original continuation underneath. This equality includes every
intervening request and every early failure. -/
theorem eval_stack (d : Dispatch) (env : Env) (e : Expr) (tail : List Task) (stack : List Val) :
    execute d (.eval env e :: tail) stack =
      (evalExpr d env e).bind (fun v => execute d tail (v::stack)) := by
  cases e with
  | lit | fnVal => rw [execute]; rfl
  | place i p => rw [execute]; rfl
  | block b => rw [execute]; exact eval_stack d env b tail stack
  | pair a b =>
    rw [execute, eval_stack d env a]
    simp only [evalExpr,Tree.bind_assoc,Tree.bind_done]
    congr 1
    funext x
    rw [eval_stack d env b]
    congr 1
    funext y
    rw [execute]
  | branch c y n =>
    rw [execute, eval_stack d env c]
    simp only [evalExpr,Tree.bind_assoc]
    congr 1
    funext v
    cases v with
    | boolean b =>
      cases b with
      | false => rw [execute]; exact eval_stack d env n tail stack
      | true => rw [execute]; exact eval_stack d env y tail stack
    | word | unit | strings | bytes | words | commands | signed | envMap | str | pair | fnVal | closed => rw [execute] <;> simp [choose]
  | bind i ty rhs rest =>
    rw [execute, eval_stack d env rhs]
    simp only [evalExpr,Tree.bind_assoc]
    congr 1
    funext x
    rw [execute,eval_stack d ((i,x)::env) rest]
  | dropThen rhs rest =>
    rw [execute, eval_stack d env rhs]
    simp only [evalExpr,Tree.bind_assoc]
    congr 1
    funext x
    rw [execute,eval_stack d env rest]
  | scalar _ as | host _ _ as =>
    rw [execute, args_stack d env as]
    simp only [evalExpr,Tree.bind_assoc]
    apply args_ext d env as
    intro vs h
    rw [execute,← h,split_push]
  | call name as | close name _ as =>
    rw [execute, args_stack d env as]
    simp only [evalExpr,Tree.bind_assoc]
    apply args_ext d env as
    intro vs h
    rw [execute,← h,split_push] <;> rfl
  | invoke callee as =>
    rw [execute, eval_stack d env callee]
    simp only [evalExpr, Tree.bind_assoc]
    congr 1
    funext f
    rw [args_stack]
    apply args_ext d env as
    intro vs h
    rw [execute, ← h, split_push]

theorem args_stack (d : Dispatch) (env : Env) (as : Args) (tail : List Task) (stack : List Val) :
    execute d (pushArgs env as tail) stack =
      (evalArgs d env as).bind (fun vs => execute d tail (vs.reverse ++ stack)) := by
  cases as with
  | nil => simp [pushArgs,evalArgs]
  | cons a as =>
    simp only [pushArgs,eval_stack d env a, args_stack d env as, evalArgs,Tree.bind_assoc,
      Tree.bind_done,List.reverse_cons,List.append_assoc,List.singleton_append]
end

private def finish : List Val → Tree Val
  | [v] => .done v
  | _ => .failed "invalid return stack"

/-- Each nested call starts with a fresh parameter frame and an empty local
operand stack. Its caller receives the returned operand or the same error. -/
def invoke (p : Program) : Nat → Dispatch
  | 0,_,_ => .cutoff
  | depth+1,name,args => match p name with
    | none => .failed "unknown function"
    | some f => if f.params.length == args.length then
        (execute (invoke p depth) [.eval (f.params.zip args) f.body] []).bind finish
      else .failed "wrong arity"

theorem invoke_eq_source (p : Program) (depth : Nat) : invoke p depth = source p depth := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
    funext name args
    cases f : p name with
    | none => simp [invoke,source,f]
    | some fn =>
      simp only [invoke,source,f,ih]
      split
      · rw [eval_stack,Tree.bind_assoc]
        simp [execute,finish]
      · rfl

end Risp.IOCEK
