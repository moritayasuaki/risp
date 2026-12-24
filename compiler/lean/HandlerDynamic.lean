import HandlerWFCore

/-!
For input-dependent recursion it is enough to compare calls reached by
evaluation. For example a test for empty input may guard the call on
its tail. Quantifying over both Boolean results independently of that
test would lose the strict decrease on the recursive path.
-/
namespace Risp.HandlerWF

open IOCompiler (Val)
open IOEffects (Request Reply)
open EffectHandlers (Row Select)
open DeepHandlers (Flow Code execute)
open HandlerComposition (Term Group direct lexical lowerGroup unfoldGroup)
open HandlerRecursion (Calls inlineCalls)

variable {ι : Type} {rows : ι → Row} {rel : ι → ι → Prop} {i j : ι}

/-- A lexical handler preserves convergence for all of its actual
requests, resumed values and deferred actions. -/
theorem Approaches.lexical {x : Flow d n} {y : Nat → Flow d n}
    {sel : Select} {reply : String → List Val → Val → Nat × Val}
    {pre : String → List Val → (m : Nat) → Flow (m+1) (m+1)}
    {pre' : Nat → String → List Val → (m : Nat) → Flow (m+1) (m+1)}
    {post : String → List Val → Val → Val → Flow d d}
    {post' : Nat → String → List Val → Val → Val → Flow d d}
    (body : Approaches x y)
    (start : ∀ key vs m, Approaches (pre key vs m) (fun k => pre' k key vs m))
    (finish : ∀ key vs saved v, Approaches (post key vs saved v)
      (fun k => post' k key vs saved v)) :
    Approaches (lexical sel pre reply post x)
      (fun k => lexical sel (pre' k) reply (post' k) (y k)) := by
  simp only [← HandlerComposition.split_scope]
  refine Approaches.discharge body (fun _ => rfl) ?_ ?_
  · exact fun key vs m => (start key vs m).bind fun _ => .transfer .done
  · exact fun key vs saved v => finish key vs saved.saved v.value

/-- If the call environments agree in the limit at every smaller
instance, the whole body agrees in the limit. No assumptions about
other invocations, even other invocations of this same function. -/
def Follows (rel : ι → ι → Prop) (i : ι) (t : Term rows r) : Prop :=
  ∀ (f : Calls ι) (g : Nat → Calls ι),
    (∀ j, rel j i → ∀ n, Approaches (f j n) (fun k => g k j n)) →
    ∀ n, Approaches (direct f n t) (fun k => direct (g k) n t)

theorem Follows.ret {v : Val} : Follows rel i (.ret (rows := rows) v) :=
  fun _ _ _ _ => .done

theorem Follows.fail {e : String} : Follows rel i (.fail (rows := rows) e) :=
  fun _ _ _ _ => .failed

theorem Follows.call (decrease : rel j i) : Follows rel i (.call (rows := rows) j) := by
  intro f g step n
  simp only [direct]
  exact (step j decrease n).bind fun _ => .done

theorem Follows.ask {q : Request} {read : Reply q → Val} {site : Option Nat} :
    Follows rel i (.ask (rows := rows) q read site) :=
  fun _ _ _ _ => .ask fun _ => .done

theorem Follows.perform {site : Nat} {key : String} {args : List Val} :
    Follows rel i (.perform (rows := rows) site key args) :=
  fun _ _ _ _ => .request fun _ => .done

theorem Follows.widen {a : Term rows r} {sub : r ⊆ s}
    (ha : Follows rel i a) : Follows rel i (.widen a sub) := ha

theorem Follows.letIn {a : Term rows r} {k : Val → Term rows s}
    (ha : Follows rel i a) (hk : ∀ v, Follows rel i (k v)) :
    Follows rel i (.letIn a k) := by
  intro f g step n
  simp only [direct]
  exact (ha f g step n).bind fun x => hk x.value f g step n

theorem Follows.scope {sel : Select} {body : Term rows inner} {pre post : String → Row}
    {start : (key : String) → List Val → Term rows (pre key)}
    {reply : String → List Val → Val → Nat × Val}
    {finish : (key : String) → List Val → Val → Val → Term rows (post key)}
    (hb : Follows rel i body) (hs : ∀ key vs, Follows rel i (start key vs))
    (hf : ∀ key vs env v, Follows rel i (finish key vs env v)) :
    Follows rel i (.scope sel body start reply finish) := by
  intro f g step n
  simp only [direct]
  refine Approaches.bind (Approaches.lexical (hb f g step n) ?_ ?_) fun _ => .done
  · exact fun key vs m => hs key vs f g step (m+1)
  · exact fun key vs env v => hf key vs env v f g step n

/-- The syntactic descent criterion is a special case. -/
theorem Follows.of_below {t : Term rows r} (h : Below rel i t) : Follows rel i t := by
  induction t with
  | ret => exact .ret
  | fail => exact .fail
  | ask => exact .ask
  | perform => exact .perform
  | call => exact .call h
  | letIn _ _ a k => exact .letIn (a h.1) (fun v => k v (h.2 v))
  | scope _ _ _ _ _ b s f =>
    exact .scope (b h.1) (fun k vs => s k vs (h.2.1 k vs))
      (fun k vs env x => f k vs env x (h.2.2 k vs env x))
  | widen _ _ ih => exact .widen (ih h)

/-- Compiled calls recurse on their actual arguments. A call outside
the relation yields a cutoff, ruled out by the proof below. -/
def dynamicCompile (rel : ι → ι → Prop) [DecidableRel rel]
    (wf : WellFounded rel) (group : Group rows) : ι → Code false :=
  wf.fix (C := fun _ => Code false) fun i recCall =>
    inlineCalls (fun j => if h : rel j i then recCall j h else .cutoff) (lowerGroup group i)

/-- Each individual run converges to the compiled tree. A host can
choose any string, even one longer than any proposed preview. -/
theorem dynamic_total (rel : ι → ι → Prop) [DecidableRel rel]
    (wf : WellFounded rel) (group : Group rows) (follows : ∀ i, Follows rel i (group i))
    (i : ι) (n : Nat) :
    Approaches (execute n (dynamicCompile rel wf group i))
      (fun k => unfoldGroup group k i n) := by
  induction i using wf.induction generalizing n with
  | h i ih =>
    let callee := fun j => if _ : rel j i then dynamicCompile rel wf group j else .cutoff
    let calls : Calls ι := fun j m => execute m (callee j)
    have step (j : ι) (h : rel j i) (m : Nat) :
        Approaches (calls j m) (fun k => unfoldGroup group k j m) := by
      unfold calls callee
      rw [dif_pos h]
      exact ih j h m
    have correct : execute n (dynamicCompile rel wf group i) = direct calls n (group i) := by
      conv => lhs; unfold dynamicCompile; rw [WellFounded.fix_eq]
      change execute n (inlineCalls callee (lowerGroup group i)) = _
      rw [DeepHandlers.lowering_correct,
        HandlerRecursion.inline_correct (f := calls) (g := callee)
          (fun j m => (DeepHandlers.lowering_correct (callee j) m).symm)]
      exact HandlerComposition.lower_correct calls _ n
    rw [correct]
    exact .shift (follows i calls (unfoldGroup group) step n)

#print axioms Follows.of_below
#print axioms dynamic_total

end Risp.HandlerWF
