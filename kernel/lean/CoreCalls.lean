import CoreTyping
import CallMachine

namespace Risp.Core.Lowering
def port : OperandType → Risp.CallMachine.Port
  | .value t => .owned t
  | .descriptor t => .shared t

def stack (req : List Request) := req.reverse.map (fun p => port p.2)

theorem actual_ports (env : Env) (s : Sig) :
    stack (actuals env s.params) = Risp.CallMachine.Sig.inputs s := by
  simp only [stack, actuals, Risp.CallMachine.Sig.inputs, List.map_reverse, List.map_map]
  congr 1
  apply List.map_congr_left
  intro p _
  by_cases shared : p.mode = .shared <;> simp [Risp.CallMachine.Formal.port, shared, port]

/-- After left-to-right evaluation, the stack has the operands in reverse
    source order above the suspended continuation. -/
theorem direct_call {p : Program} {m : Risp.CallMachine.Module} (same : m.globals = p.globals)
    (rule : Rule p [] env (.call n args) req (.value result))
    (next : Risp.CallMachine.Checks m ret k (.owned result::rest)) :
    Risp.CallMachine.Checks m ret (.call ⟨n,args⟩ k) (stack req ++ rest) := by
  cases rule with
  | call found inst =>
    rw [actual_ports]
    apply Risp.CallMachine.Checks.call _ next
    simp [Risp.CallMachine.Label.signature,same,found,inst]

theorem pointer_literal {p : Program} {m : Risp.CallMachine.Module} (same : m.globals = p.globals)
    (rule : Rule p [] env (.pointer n args) req (.value t))
    (next : Risp.CallMachine.Checks m ret k (.owned t::rest)) :
    Risp.CallMachine.Checks m ret (.literal (.function ⟨n,args⟩) k) rest := by
  cases rule with
  | pointer found inst owned =>
    apply Risp.CallMachine.Checks.literal _ next
    apply Risp.CallMachine.Typed.function _ owned
    simp [Risp.CallMachine.Label.signature,same,found,inst]

theorem indirect_call (rule : Rule p [] env (.invoke args result) req (.value t))
    (next : Risp.CallMachine.Checks m ret k (.owned t::rest)) :
    Risp.CallMachine.Checks m ret (.invoke args.length k) (stack req ++ rest) := by
  cases rule
  simpa [stack, vals, port, List.map_reverse, List.map_map, Function.comp_def,
    List.reverse_cons, List.append_assoc] using
    (Risp.CallMachine.Checks.invoke (args := args) next)

#print axioms direct_call
#print axioms pointer_literal
#print axioms indirect_call
end Risp.Core.Lowering
