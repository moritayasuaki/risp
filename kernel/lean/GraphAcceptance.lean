import CoreGraph

namespace Risp.Core.Graph

def passesFlow (m : Module) :=
  m.defs.all (fun d => (Graph.verify m.program d).toBool)

theorem checked_of_resolved
    (resolved : (Source.prepare src).map Source.Certificate.image = .ok image)
    (flow : passesFlow image = true) :
    (Graph.prepare src).map (fun c => c.source.image) = .ok image := by
  cases e : Source.prepare src with
  | error msg => rw [e] at resolved; contradiction
  | ok cert =>
    rw [e] at resolved
    have imageEq : cert.image = image := Except.ok.inj resolved
    subst image
    change cert.image.defs.all _ = true at flow
    simp [Graph.prepare,e,bind,Except.bind,flow,pure,Except.pure,Except.map]

theorem table_verdict (p : Program) (d : Definition) :
    (Graph.verify p d).toBool = (Graph.tables p d).toOption.any (fun g =>
      g.memory.validate g.memory.infer && g.loans.validate g.loans.infer) := by
  unfold Graph.verify
  cases ht : Graph.tables p d with
  | error msg => rfl
  | ok g =>
    simp only [bind,Except.bind,Except.toOption,Option.any_some]
    split
    · rename_i i l hi hl
      have mv : g.memory.validate g.memory.infer = true := by
        cases h : g.memory.validate g.memory.infer with
        | false => simp [Risp.Flow.Resolved.check,h] at hi
        | true => rfl
      have lv : g.loans.validate g.loans.infer = true := by
        cases h : g.loans.validate g.loans.infer with
        | false => simp [Risp.Loans.Program.check,h] at hl
        | true => rfl
      rw [mv,lv]
      rfl
    · rename_i impossible
      cases hm : g.memory.validate g.memory.infer <;> cases hl : g.loans.validate g.loans.infer <;> try rfl
      exact False.elim (impossible g.memory.infer g.loans.infer (by simp [Risp.Flow.Resolved.check,hm])
        (by simp [Risp.Loans.Program.check,hl]))

end Risp.Core.Graph
