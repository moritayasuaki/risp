import HandlerStringValues
import HandlerStringFlow

/-!
Abstract handlers use the same captured slots, operation arguments and
delayed answer transformations as lexical handlers. Each continuation
receives a symbolic reply. Captured values keep their meanings when
reads extend the world between the prefix, transfer and suffix.
-/
namespace Risp.HandlerGroup.Strings

open IOCompiler (Val)
open IOFront (Ty)
open HandlerComposition (direct lexical)
open HandlerRecursion (Calls)

structure AbstractActions (n : Nat) where
  site : Nat
  start : List Val → (i : Nat) → DeepHandlers.Flow (i+1) (i+1)
  finish : Val → Val → DeepHandlers.Flow n n

def absAction (n : Nat) (outer : Locals) (site : Nat) (caps saved : List (Nat × Ty))
    (before reply : Locals → (i : Nat) → DeepHandlers.Flow (i+1) (i+1))
    (after : Locals → Val → DeepHandlers.Flow n n) : AbstractActions n where
  site := site
  start args i :=
    match captureValues outer caps with
    | none => .failed "missing handler capture"
    | some captured =>
      let locals : Locals := fun j => (captured ++ args)[j]?
      match captureValues locals saved with
      | none => .failed "missing deferred capture"
      | some values =>
        DeepHandlers.bind (before locals i) fun _ =>
          DeepHandlers.bind (reply locals i) fun v =>
            .done ⟨.pair v.value (IOCompiler.packClosure "#after" values), .unit⟩
  finish value answer :=
    match value with
    | .pair _ frame =>
      match deferred lexicalApply frame answer with
      | none => .failed "invalid deferred action"
      | some vs => after (fun j => vs[j]?) answer
    | _ => .failed "missing clause result"

def ActionsSim (horizon : Nat) (w : World) (calls : Calls Instance) (n : Nat) {ρ rows} (a : Actions ρ rows)
    (b : AbstractActions n) : Prop :=
  (∀ z, w <+: z → ∀ args args', Rels z args args' → ∀ i,
    Sim horizon z (direct calls (i+1) (a.start args)) (b.start args' i)) ∧
  ∀ z, w <+: z → ∀ v v', Rel z v v' → ∀ x x', Rel z x x' →
    Sim horizon z (direct calls n (a.finish v x)) (b.finish v' x')

/-- Capture and frame unpacking either fail together or supply related slots. -/
private theorem slots {xs ys : Option (List Val)}
    (h : ∀ z, w <+: z → ys.map (List.map (realize z)) = xs) :
    (xs = none ∧ ys = none) ∨
    ∃ us vs, xs = some us ∧ ys = some vs ∧ Rels w us vs := by
  have here := h w List.prefix_rfl
  cases ys with
  | none => exact .inl ⟨here.symm, rfl⟩
  | some vs =>
    refine .inr ⟨_, vs, here.symm, rfl, ?_⟩
    intro z ext
    exact Option.some.inj ((h z ext).trans here.symm)

private theorem deferred_slots {frame frame' x x' : Val}
    (hf : Rel w frame frame') (hx : Rel w x x') (z : World) (ext : w <+: z) :
    (deferred lexicalApply frame' x').map (List.map (realize z)) =
      deferred lexicalApply frame x := by
  have args : Rels w [x,x] [x',x'] := hx.cons (hx.cons (fun _ _ => rfl))
  unfold deferred
  rw [← hf.apply args z ext]
  cases lexicalApply frame' [x', x'] <;> rfl

theorem action_sim {horizon : Nat} {calls : Calls Instance} {n : Nat} {outer outer' : Locals} {site : Nat}
    {caps saved : List (Nat × Ty)} {ρ pre r post}
    {before : Locals → Body ρ pre} {reply : Locals → Body ρ r}
    {after : Locals → Val → Body ρ post}
    {before' reply' : Locals → (i : Nat) → DeepHandlers.Flow (i+1) (i+1)}
    {after' : Locals → Val → DeepHandlers.Flow n n}
    (hl : Envs w outer outer')
    (hb : ∀ z, w <+: z → ∀ l l', Envs z l l' → ∀ i,
      Sim horizon z (direct calls (i+1) (before l)) (before' l' i))
    (hr : ∀ z, w <+: z → ∀ l l', Envs z l l' → ∀ i,
      Sim horizon z (direct calls (i+1) (reply l)) (reply' l' i))
    (ha : ∀ z, w <+: z → ∀ l l', Envs z l l' → ∀ v v', Rel z v v' →
      Sim horizon z (direct calls n (after l v)) (after' l' v')) :
    ActionsSim horizon w calls n (action lexicalApply outer site caps saved before reply after)
      (absAction n outer' site caps saved before' reply' after') := by
  constructor
  · intro z ext args args' ra i
    rcases slots (hl.capture caps) with ⟨no, no'⟩ | ⟨xs, ys, found, found', rc⟩
    · simp only [action, absAction, no, no']
      exact .failed
    simp only [action, absAction, found, found']
    have locals := ((rc.mono ext).append ra).env
    rcases slots (locals.capture saved) with ⟨no, no'⟩ | ⟨vs, vs', ok, ok', rs⟩
    · simp only [no, no']
      exact .failed
    simp only [ok, ok', direct]
    refine Sim.bind (hb z ext _ _ locals i) ?_
    intro u more _ _ _
    refine Sim.bind (hr u (ext.trans more) _ _ (locals.mono more) i) ?_
    intro k reads v v' rv
    refine .done ?_
    intro p hp
    change Val.pair (realize p v'.value) (realize p (IOCompiler.packClosure "#after" vs')) = _
    rw [rv p hp, rs.pack "#after" p (more.trans (reads.trans hp))]
  · intro z ext v v' rv x x' rx
    have eq := rv.here
    subst v
    cases v' <;> try exact .failed
    case pair a frame =>
      have hf : Rel z (realize z frame) frame := by
        intro u more
        have h : Val.pair (realize u a) (realize u frame) =
            Val.pair (realize z a) (realize z frame) := rv u more
        exact (Val.pair.inj h).2
      simp only [action, absAction, realize, mapText]
      rcases slots (deferred_slots hf rx) with ⟨no, no'⟩ | ⟨vs, vs', ok, ok', values⟩
      · simp only [no, no']
        exact .failed
      simp only [ok, ok']
      exact ha z ext _ _ values.env _ _ rx

def absScope (n : Nat) (t : DeepHandlers.Flow n n) (arms : List Arm)
    (clauses : String → AbstractActions n) : DeepHandlers.Flow n n :=
  let result := lexical (handles arms)
    (fun key args => (clauses key).start args)
    (fun key _ v => ((clauses key).site, replyOf v))
    (fun key _ => (clauses key).finish) t
  DeepHandlers.bind result fun x => .done ⟨x.value, .unit⟩

theorem scope_sim {horizon : Nat} {calls : Calls Instance} {n : Nat} {ρ inner} {t : Body ρ inner}
    {t' : DeepHandlers.Flow n n} {arms : List Arm} {rs : ArmRows}
    {clauses : (key : String) → Actions ρ (rs key)} {clauses' : String → AbstractActions n}
    (body : Sim horizon w (direct calls n t) t')
    (hs : ∀ key, ActionsSim horizon w calls n (clauses key) (clauses' key)) :
    Sim horizon w (direct calls n (scope t arms clauses)) (absScope n t' arms clauses') := by
  simp only [scope, absScope, direct]
  refine Sim.bind (Sim.lexical body ?_ ?_ ?_) (fun _ _ _ _ rel => .done rel)
  · exact fun z ext key => (hs key).1 z ext
  · intro z _ _ _ _ _ v v' rel u ext
    rw [← rel u ext]
    cases v' <;> rfl
  · exact fun z ext key _ _ _ => (hs key).2 z ext

#print axioms action_sim
#print axioms scope_sim
end Risp.HandlerGroup.Strings
