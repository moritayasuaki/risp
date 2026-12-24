import HandlerComposition

/-!
A sufficient termination condition for lexical handler groups. A call
strictly decreases the rank of its caller. Cases are checked independently,
so siblings reuse their budget. Installing a handler and resuming do not
consume call depth. A finished computation can still report a host error.
-/
namespace Risp.HandlerComposition
open IOCompiler (Val)
open IOEffects (Handler)
open EffectHandlers (Row)
open ContLinear (ControlObserver)
open DeepHandlers (execute report)

variable {ι : Type} {rows : ι → Row}

/-- Check every lexical branch, including the code which runs after
resumption. A callback index can carry its captures and actual arguments. -/
def Smaller (rank : ι → Nat) (bound : Nat) : Term rows r → Prop
  | .ret _ | .fail _ | .ask .. | .perform .. => True
  | .call i => rank i < bound
  | .letIn first next => Smaller rank bound first ∧ ∀ x, Smaller rank bound (next x)
  | .scope _ body start _ finish =>
    Smaller rank bound body ∧
    (∀ k args, Smaller rank bound (start k args)) ∧
    ∀ k args env x, Smaller rank bound (finish k args env x)
  | .widen t _ => Smaller rank bound t

def Ranked (group : Group rows) (rank : ι → Nat) : Prop :=
  ∀ i, 0 < rank i ∧ Smaller rank (rank i) (group i)

/-- Lowering preserves strict descent even when the caller owns a token. -/
theorem compile_smaller {rank : ι → Nat} {bound : Nat} (t : Term rows r)
    (k : Val → HandlerRecursion.Term ι b) (ok : Smaller rank bound t)
    (tail : ∀ x, HandlerRecursion.Smaller rank bound (k x)) :
    HandlerRecursion.Smaller rank bound (compile t k) := by
  induction t generalizing b with
  | ret v => exact tail v
  | fail => trivial
  | call => exact ⟨ok, tail⟩
  | ask => exact fun _ => tail _
  | perform => exact tail
  | letIn _ _ first next => exact first _ ok.1 fun x => next x k (ok.2 x) tail
  | widen _ _ ih => exact ih k ok tail
  | scope _ _ _ _ _ bh sh fh =>
    obtain ⟨body, start, finish⟩ := ok
    refine ⟨?_, ?_, bh _ body (fun _ => trivial), tail⟩
    · exact fun key args => sh key args _ (start key args) (fun _ => trivial)
    · exact fun key args r x => fh key args r.saved x _ (finish key args r.saved x)
        (fun _ => trivial)

variable {group : Group rows} {rank : ι → Nat}

theorem Ranked.lower (ranked : Ranked group rank) :
    HandlerRecursion.Ranked (lowerGroup group) rank :=
  fun i => ⟨(ranked i).1, compile_smaller (group i) .done (ranked i).2 (fun _ => trivial)⟩

/-- At the declared bound every direct execution has a result. The
compiled execution returns the same report with any sufficient depth. -/
theorem termination (ranked : Ranked group rank) {depth : Nat} {i : ι}
    (bound : rank i ≤ depth) (host : Handler σ) (s : σ) (control : ControlObserver σ) :
    let r := sourceRun group i host s control (rank i)
    r.result ≠ none ∧ targetRun group i host s control depth = r := by
  unfold sourceRun
  rw [← lexical_unfolding]
  exact HandlerRecursion.termination ranked.lower bound host s control

/-- The two evaluators may choose different sufficient bounds. Equality
includes the full control and I/O trace, host state and next token ID. -/
theorem ranked_agreement (ranked : Ranked group rank) {d e : Nat} {i : ι}
    (a : rank i ≤ d) (b : rank i ≤ e) (host : Handler σ) (s : σ)
    (control : ControlObserver σ) :
    let r := sourceRun group i host s control d
    r.result ≠ none ∧ targetRun group i host s control e = r := by
  obtain ⟨_, src⟩ := termination ranked a host s control
  rw [agreement] at src
  rw [src]
  exact termination ranked b host s control

private theorem standalone_smaller (t : Standalone r) :
    Smaller (fun _ => 0) 0 t := by
  induction t with
  | ret | fail | ask | perform => trivial
  | call i => exact nomatch i
  | letIn _ _ first next => exact ⟨first, next⟩
  | scope _ _ _ _ _ body start finish => exact ⟨body, start, finish⟩
  | widen _ _ ih => exact ih

/-- No calls means no recursion budget. The entry need not have a closed
row to rule out cutoff, since unhandled operations are terminal errors. -/
theorem standalone_termination (t : Standalone r) (host : Handler σ) (s : σ)
    (control : ControlObserver σ) :
    (report host (execute 0 (lower t)) s control).result ≠ none := by
  rw [standalone_correct]
  unfold source
  rw [← lower_correct]
  have ok := compile_smaller t .done (standalone_smaller t) (fun _ => trivial)
  have total := HandlerRecursion.total_eval (calls := Empty.elim) ok (fun i => nomatch i) 0
  exact total.observe host [] 0 s control

#print axioms Ranked.lower
#print axioms termination
#print axioms ranked_agreement
#print axioms standalone_termination
end Risp.HandlerComposition
