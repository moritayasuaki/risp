import SoundCalls
import CompilerInvocation

namespace Risp.Core.Sound

open Risp.Compiler (Scalar argNames)
open Risp.Compiler.Invocation (Arg valuation)

private theorem read_member {xs : List Arg} (distinct : (xs.map Arg.binder).Nodup)
    (mem : a ∈ xs) :
    read (enter (xs.map Arg.formal) (xs.map Arg.value)) ⟨a.binder,[]⟩ = some a.value := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    have cons : enter (x.formal::xs.map Arg.formal) (x.value::xs.map Arg.value) =
        bind (enter (xs.map Arg.formal) (xs.map Arg.value)) x.binder x.value := by
      simp only [enter,Arg.formal]
      cases x.mutable <;> rfl
    simp only [List.map_cons,cons,read_bind]
    rcases List.mem_cons.mp mem with rfl | tail
    · simp
    · simp only [List.map_cons,List.nodup_cons] at distinct
      have different : a.binder ≠ x.binder :=
        fun eq => distinct.1 (eq ▸ List.mem_map_of_mem tail)
      simpa [different] using ih distinct.2 tail

/-- An aligned use in the scalar backend gets the same value from the
renamed argument slot as from the source evaluator's lexical store. -/
theorem arg_read {d : Definition} {i : Nat} {k : Scalar} (xs : List Arg)
    (sigOK : d.sig.params = xs.map Arg.formal)
    (distinct : (d.sig.params.map Formal.id).Nodup)
    (aligned : Compiler.aligned d (i,k) = true) :
    read (enter d.sig.params (xs.map Arg.value)) ⟨i,[]⟩ =
      some (k.value (valuation xs k (argNames d i))) := by
  let pos := argNames d i
  have lookup : ((xs[pos]?).map Arg.formal).any (fun p => p.id == i && p.ty == k.ty) = true := by
    simpa [Compiler.aligned,sigOK,List.getElem?_map,pos] using aligned
  cases atArg : xs[pos]? with
  | none => simp [atArg] at lookup
  | some a =>
    have ident : a.binder = i ∧ a.kind.ty = k.ty := by simpa [atArg,Arg.formal] using lookup
    have kind : a.kind = k := by
      have eq := ident.2
      generalize a.kind = k0 at eq ⊢
      cases k0 <;> cases k <;> first | rfl | contradiction
    have unique : (xs.map Arg.binder).Nodup := by
      simpa [sigOK,List.map_map,Function.comp_def,Arg.formal] using distinct
    obtain ⟨rfl,rfl⟩ := And.intro ident.1 kind
    change _ = some (a.kind.value (valuation xs a.kind pos))
    simp only [sigOK,valuation,atArg]
    exact read_member unique (List.mem_of_getElem? atArg)

#print axioms arg_read

end Risp.Core.Sound
