import TypeSoundness
import SoundArguments

/-!
Relate the ordinary value semantics to both the concrete machine and the
compiler's scalar target semantics. Start with raw arguments and a body
reconstructed by the compiler checker. No successful evaluation premise.
-/
namespace Risp.Core.Sound
open Risp.Compiler (Scalar Rust Body Valuation aligned argNames rename_eval)
open Risp.Compiler.Invocation (Arg valuation scalar_driver)

/-- Each free variable must have its scalar value in the lexical store. -/
theorem scalar_expr (m : Module) (call : Dispatch) (sub : Subst) (s : Store)
    (vars : Valuation) {k : Scalar} (e : Rust k)
    (ready : ∀ i t, (i,t) ∈ e.uses → read s ⟨i,[]⟩ = some (t.value (vars t i))) :
    eval m call sub e.core s = .ok (k.value (e.eval vars),s) := by
  induction e with
  | unit | bit | word | symbol => rfl
  | «variable» k id =>
    simp only [Rust.core,node,List.foldr_nil,eval,evalChildren,perform,
      ready id k (by simp [Rust.uses]),fetch,Rust.eval]
  | isZero x ih =>
    have arg := ih ready
    simp only [Rust.core,node,List.foldr_cons,List.foldr_nil,eval,evalChildren,perform,applyArgs,
      arguments,arg,Result.thenDo,primitive,Rust.eval,Scalar.value]
  | add32 a b left right | symEq a b left right =>
    have l := left (fun i t mem => ready i t (List.mem_append_left _ mem))
    have r := right (fun i t mem => ready i t (List.mem_append_right _ mem))
    simp only [Rust.core,node,List.foldr_cons,List.foldr_nil,eval,evalChildren,perform,applyArgs,
      arguments,l,r,Result.thenDo,primitive,Rust.eval,Scalar.value]
  | branch c yes no cond left right =>
    have test := cond (fun i t mem => ready i t (by simp [Rust.uses,mem]))
    have l := left (fun i t mem => ready i t (by simp [Rust.uses,mem]))
    have r := right (fun i t mem => ready i t (by simp [Rust.uses,mem]))
    cases h : c.eval vars <;>
      simp only [Rust.core,node,List.foldr_cons,List.foldr_nil,eval,evalChildren,perform,
        test,h,Result.thenDo,Rust.eval,Scalar.value,Bool.false_eq_true,if_false,if_true,l,r]

private theorem scalar_inputs (xs : List Arg) (token : Nat) :
    inputs token (xs.map Arg.actual) = xs.map Arg.value := by
  induction xs generalizing token with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,inputs,ih,List.cons.injEq,and_true]
    obtain ⟨binder,k,writable,val,ok⟩ := x
    cases k <;> rfl

/-- Agreement on general public scalar functions. The target expression is
evaluated using its compiler-assigned parameter numbers. The concrete
machine pays a transition cost, while a single call level suffices for
this nonrecursive fragment in the value semantics. -/
theorem scalar_agreement {m : Module} {bytes : ByteArray} {d : Definition}
    (accepted : (Graph.prepare bytes).map (fun c => c.source.image) = .ok m)
    (b : Body d) (xs : List Arg)
    (found : m.defs.find? (·.label == d.label) = some d)
    (publicName : LastUse.Front.identifier d.label = true)
    (typing : d.sig = ⟨[],xs.map Arg.formal,b.kind.ty⟩) :
    let key := CallMachine.Label.mk d.label []
    let raw := xs.map Arg.actual
    let result := b.kind.value ((b.tree.rename (argNames d)).eval (valuation xs))
    (∀ n, execute bytes key raw (n+1) = .ok (.ok result)) ∧
    ∃ start stop cost, Machine.initial m key raw = .ok start ∧
      Machine.Canonical.Path m start stop ∧ Machine.returned stop = some result ∧
      stop.store = [] ∧ ∀ fuel ≥ cost, Machine.run m fuel start = .ok result := by
  dsimp only
  have concrete := scalar_driver b xs found publicName typing
  refine ⟨?_,concrete⟩
  obtain ⟨start,_,_,init,_⟩ := concrete
  have params : d.sig.params = xs.map Arg.formal := by rw [typing]
  intro n
  unfold execute
  cases success : Graph.prepare bytes with
  | error msg => rw [success] at accepted; contradiction
  | ok c =>
    rw [success] at accepted
    simp only [Except.map,Except.ok.injEq] at accepted
    subst m
    simp only [Bind.bind,Except.bind,init,Pure.pure,Except.pure,run,dispatch,found,scalar_inputs,
      ← b.source,rename_eval]
    have body := scalar_expr c.source.image (run c.source.image n)
      (Generics.bindings d.sig.vars []) (enter d.sig.params (xs.map Arg.value))
      (fun k i => valuation xs k (argNames d i)) b.tree
      (fun _ _ mem => arg_read xs params b.distinct (List.all_eq_true.mp b.bound _ mem))
    rw [body]
    rfl

#print axioms scalar_agreement
end Risp.Core.Sound
