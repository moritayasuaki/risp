import HandlerGroupSemantics

/-!
A syntactically recognized test or call argument depends only on a
lexical slot. Its evaluation is independent of the call environment,
the continuation number and any host replies.
-/
namespace Risp.HandlerGroup.InputRank
open IOCompiler (Val)
open HandlerRecursion (Calls)
open HandlerComposition (direct)

inductive Fact where
  | unknown
  | localArg (idx : Nat)
  | tail (idx : Nat)
  | empty (idx : Nat)
  | pred (idx : Nat)
  | zero (idx : Nat)
  deriving DecidableEq

def fact : Expr → Fact
  | .localVar i => .localArg i
  | .op .tail _ [.localVar i] => .tail i
  | .op .equal _ [.localVar i, .lit (.str "")]
  | .op .equal _ [.lit (.str ""), .localVar i] => .empty i
  | .op .isZero _ [.localVar i] => .zero i
  | .op .add _ [.localVar i, .lit (.word 4294967295)]
  | .op .add _ [.lit (.word 4294967295), .localVar i] => .pred i
  | _ => .unknown

def Says (l : Locals) (v : Val) : Fact → Prop
  | .unknown => True
  | .localArg idx => l idx = some v
  | .tail idx => ∃ s, l idx = some (.str s) ∧ v = .str (stringTail s)
  | .empty idx => ∃ s, l idx = some (.str s) ∧ v = .boolean (s == "")
  | .zero idx => ∃ n : UInt32, l idx = some (.word n) ∧ v = .boolean (n == 0)
  | .pred idx => ∃ n : UInt32, l idx = some (.word n) ∧ v = .word (n + 4294967295)

/-- The guard excludes exactly the case where wrapping subtraction grows. -/
theorem pred_lt (n : UInt32) (h : 0 < n.toNat) : (n + 4294967295).toNat < n.toNat := by
  have upper := n.toNat_lt
  rw [UInt32.toNat_add]
  change (n.toNat + 4294967295) % 4294967296 < n.toNat
  omega

theorem positive_of_zero_false (n : UInt32) (h : Val.boolean false = .boolean (n == 0)) :
    0 < n.toNat := by
  apply Nat.pos_of_ne_zero
  intro eq
  have zero : n = 0 := UInt32.toNat_inj.mp eq
  simp [zero] at h

/-- A known expression either fails immediately or returns precisely
the value described by the recognized fact. -/
theorem known {s : Flow} {c : Context} {ρ : Env} {l : Locals}
    (e : Expr) (h : fact e ≠ .unknown) :
    (∃ msg, ∀ (f : Calls Instance) (n : Nat),
      direct f n (elaborate s c lexicalApply ρ l e) = .failed msg) ∨
    (∃ v, Says l v (fact e) ∧ ∀ (f : Calls Instance) (n : Nat),
      direct f n (elaborate s c lexicalApply ρ l e) = .done ⟨v,.unit⟩) := by
  cases e using fact.fun_cases with
  | case1 i =>
    cases slot : l i with
    | none =>
      left
      exact ⟨"missing local", fun f n => by simp only [elaborate, slot, direct]⟩
    | some v =>
      right
      exact ⟨v,slot,fun f n => by simp only [elaborate, slot, direct]⟩
  | case2 site i | case3 site i | case4 site i =>
    cases slot : l i with
    | none =>
      left
      exact ⟨"missing local", fun f n => by
        simp only [elaborate, arguments, slot, direct, DeepHandlers.bind]⟩
    | some v =>
      cases v with
      | str t =>
        right
        first
        | refine ⟨.str (stringTail t), ⟨t,slot,rfl⟩,?_⟩
        | refine ⟨.boolean (t == ""), ⟨t,slot,rfl⟩,?_⟩
        intro f n
        have reverse : ("" == t) = (t == "") := by
          rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, eq_comm]
        simp only [elaborate, arguments, slot, direct, DeepHandlers.bind, prim, reverse]
      | _ =>
        left
        exact ⟨"invalid primitive arguments", fun f n => by
          simp only [elaborate, arguments, slot, direct, DeepHandlers.bind, prim]⟩
  | case5 site i | case6 site i | case7 site i =>
    cases slot : l i with
    | none =>
      left
      exact ⟨"missing local", fun f n => by
        simp only [elaborate, arguments, slot, direct, DeepHandlers.bind]⟩
    | some v =>
      cases v with
      | word x =>
        right
        first
        | refine ⟨.boolean (x == 0), ⟨x,slot,rfl⟩,?_⟩
        | refine ⟨.word (x + 4294967295), ⟨x,slot,rfl⟩,?_⟩
        intro f n
        simp only [elaborate, arguments, slot, direct, DeepHandlers.bind, prim, UInt32.add_comm]
      | _ =>
        left
        exact ⟨"invalid primitive arguments", fun f n => by
          simp only [elaborate, arguments, slot, direct, DeepHandlers.bind, prim]⟩
  | case8 => exact False.elim (h (by simp_all [fact]))

#print axioms pred_lt
#print axioms positive_of_zero_false
#print axioms known
end Risp.HandlerGroup.InputRank
