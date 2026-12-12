import ContLinearity

/-! The control-aware evaluator extends the existing higher-order I/O
semantics. If every dispatched call returns an ordinary I/O tree, evaluating an
operand gives precisely that tree followed by the supplied continuation. -/
namespace Risp.ContData
open ContLinear IOCompiler IOEffects

def liftDispatch (d : Dispatch) : Calls false :=
  fun name args => liftIO (d name args) .done

private theorem lift_bind (t : Tree α) (f : α → Tree β) (k : β → Behavior b) :
    liftIO (t.bind f) k = liftIO t (fun x => liftIO (f x) k) := by
  induction t with
  | done | failed | cutoff => rfl
  | ask q answer site ih => simp [Tree.bind,liftIO,ih]

private theorem then_lift (t : Tree Val) (k : Val → Behavior b) :
    thenDo (liftIO t .done) k = liftIO t k := by
  induction t with
  | done | failed | cutoff => rfl
  | ask q answer site ih => simp [thenDo,liftIO,ih]

private theorem apply_lift (d : Dispatch) (f : Val) (vs : List Val) :
    applyValue (liftDispatch d) f vs = liftIO (applyFn d f vs) .done := by
  induction f generalizing vs <;> first | rfl | simp_all [applyValue,applyFn]

mutual
theorem value_ordinary (d : Dispatch) (e : Expr) (env : Env) (k : Val → Behavior b) :
    sourceValue (liftDispatch d) env e k = liftIO (evalExpr d env e) k := by
  cases e with
  | lit | place | fnVal => rfl
  | block e => exact value_ordinary d e env k
  | pair a c | dropThen a c =>
    simp [sourceValue,evalExpr,lift_bind,value_ordinary d a,value_ordinary d c,liftIO]
  | bind i ty a c =>
    simp [sourceValue,evalExpr,lift_bind,value_ordinary d a,value_ordinary d c]
  | branch c yes no =>
    simp only [sourceValue,evalExpr,lift_bind,value_ordinary d c]
    apply congrArg (liftIO _)
    funext v
    cases v <;> try rfl
    rename_i flag
    cases flag <;> apply value_ordinary
  | close _ _ xs | scalar _ xs | host _ _ xs =>
    simp [sourceValue,evalExpr,lift_bind,args_ordinary d xs,liftIO]
  | call f xs =>
    simp [sourceValue,evalExpr,lift_bind,args_ordinary d xs,liftDispatch,then_lift]
  | invoke f xs =>
    simp [sourceValue,evalExpr,lift_bind,value_ordinary d f,args_ordinary d xs,apply_lift,then_lift]

theorem args_ordinary (d : Dispatch) (xs : Args) (env : Env) (k : List Val → Behavior b) :
    sourceArgs (liftDispatch d) env xs k = liftIO (evalArgs d env xs) k := by
  cases xs with
  | nil => rfl
  | cons a xs =>
    simp [sourceArgs,evalArgs,lift_bind,value_ordinary d a,args_ordinary d xs,liftIO]
end

/-- An operand in the control-aware language can resume the original CEK
machine at any task and operand stack, with identical requests and failures. -/
theorem value_stack (d : Dispatch) (env : Env) (e : Expr) (tail : List IOCEK.Task)
    (stack : List Val) (k : List Val → Behavior b) :
    sourceValue (liftDispatch d) env e (fun v => liftIO (IOCEK.execute d tail (v :: stack)) k) =
      liftIO (IOCEK.execute d (.eval env e :: tail) stack) k := by
  rw [value_ordinary, IOCEK.eval_stack, lift_bind]

/-- View an ordinary higher-order I/O program as a control-language module. -/
def ordinaryModule (p : Program) : ContLinear.Module where
  ordinary := fun name => (p name).map fun f => ⟨f.params, .ret f.body⟩
  cps := fun _ => none

private theorem source_module (p : Program) (n : Nat) :
    ContLinear.source (ordinaryModule p) (fun _ _ => .failed "unknown function") n false =
      liftDispatch (IOCompiler.source p n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext name vs
    cases h : p name with
    | none => simp [ContLinear.source,ContLinear.lookup,ordinaryModule,IOCompiler.source,
                    liftDispatch,h]; rfl
    | some f =>
      have entry : ContLinear.lookup (ordinaryModule p) false name =
          some ⟨f.params, .ret f.body⟩ := by simp [ContLinear.lookup,ordinaryModule,h]
      simp only [ContLinear.source,entry,liftDispatch,IOCompiler.source,h]
      split <;> first | rfl | simp only [eval,ih,value_ordinary]

/-- For every recursion depth, both extended engines reproduce the full
interaction tree of a complete call on the original CEK machine. -/
theorem ordinary_program (p : Program) (n : Nat) (name : String) (vs : List Val) :
    let original := liftIO (IOCEK.invoke p n name vs) Behavior.done
    interpreted (ordinaryModule p) n name vs = original ∧
      compiled (ordinaryModule p) n name vs = original := by
  rw [same_interactions, and_self]
  cases n with
  | zero => rfl
  | succ n =>
    have missing : IOCEK.invoke (ordinaryModule p).basis (n+1) =
        (fun _ _ => .failed "unknown function") := by funext f xs; rfl
    simp only [interpreted,missing,source_module,liftDispatch,IOCEK.invoke_eq_source]

#print axioms value_ordinary
#print axioms args_ordinary
#print axioms value_stack
#print axioms ordinary_program
end Risp.ContData
