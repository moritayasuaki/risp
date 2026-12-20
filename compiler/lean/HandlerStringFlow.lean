import HandlerStringRelation

/-!
The world lists the concrete strings supplied by successive host reads.
A symbolic input names the slot allocated to that read. A later read
extends the world even if it occurs inside a handler clause.
-/
namespace Risp.HandlerGroup.Strings
open IOCompiler (Val)
open DeepHandlers (Flow Answer)
open IOEffects (Request Reply)

/-- A concrete execution is covered by a symbolic tree. The symbolic
requests encode unit replies, live signals, fresh text and equality tests.
Concrete and compiled I/O traces are still compared on the original trees. -/
inductive Sim {d : Nat} (horizon : Nat) : World → {n : Nat} → Flow d n → Flow d n → Prop where
  | done {x y : Answer} (h : Rel w x.value y.value) : Sim horizon w (.done x) (.done y)
  | failed {e e'} : Sim horizon w (.failed (n := n) e) (.failed e')
  | cutoff : Sim horizon w (.cutoff (n := n)) .cutoff
  /-- An unresolved call can never pass the structural inspection. -/
  | blocked {t : Flow d n} : Sim horizon w t .cutoff
  /-- Symbolic call-entry markers carry the absolute level. They have no
  concrete counterpart and never reach the host. -/
  | enter {t : Flow d n} {next : Unit → Flow d n} {level : Nat}
      (h : Sim horizon w t (next ())) :
      Sim horizon w t (.ask (.sleepMs 0) next (some level))
  /-- If the concrete approximation ends at an earlier level, comparison
  stops at the marker. The height proof excludes this case on every
  feasible path within the given horizon. -/
  | beyond {t : Flow d n} {next : Unit → Flow d n} {level : Nat}
      (tooFar : horizon < level) :
      Sim horizon w t (.ask (.sleepMs 0) next (some level))
  | unitAsk {q : Request} {next : Reply q → Flow d n}
      {next' : Reply (.print "") → Flow d n} {site site'}
      (h : ∀ x, Sim horizon w (next x) (next' ())) :
      Sim horizon w (.ask q next site) (.ask (.print "") next' site')
  | signal {next next' : Reply .signalPending → Flow d n} {site site'}
      (h : ∀ x, Sim horizon w (next x) (next' x)) :
      Sim horizon w (.ask .signalPending next site) (.ask .signalPending next' site')
  | read {q : Request} {next : Reply q → Flow d n}
      {next' : Reply .readLine → Flow d n} {site site'} (choose : Reply q → String)
      (h : ∀ x, Sim horizon (w ++ [choose x]) (next x) (next' (variableText w.length))) :
      Sim horizon w (.ask q next site) (.ask .readLine next' site')
  | test {t : Flow d n} {a b : String} {next : Reply (.pathWithin a b) → Flow d n} {site}
      (v : Bool) (ok : ∀ z, w <+: z → (value z a == value z b) = v)
      (h : Sim horizon w t (next v)) : Sim horizon w t (.ask (.pathWithin a b) next site)
  | request {key args args' site site'} {next next' : Val → Flow d n}
      (argsRel : Rels w args args') (h : ∀ z, w <+: z → ∀ x y, Rel z x y → Sim horizon z (next x) (next' y)) :
      Sim horizon w (.request site key args next) (.request site' key args' next')
  | create {site site'} {t t' : Flow d (n+1)} (h : Sim horizon w t t') :
      Sim horizon w (.create site t) (.create site' t')
  | transfer {site site' v v'} {t t' : Flow d n} (h : Sim horizon w t t') :
      Sim horizon w (.transfer site v t) (.transfer site' v' t')

/-- The continuation inherits all reads performed by the body. -/
theorem Sim.bind {t t' : Flow m n} {f g : Answer → Flow d m} (h : Sim horizon w t t')
    (step : ∀ z, w <+: z → ∀ x y : Answer, Rel z x.value y.value → Sim horizon z (f x) (g y)) :
    Sim horizon w (DeepHandlers.bind t f) (DeepHandlers.bind t' g) := by
  suffices ∀ {v i} {x y : Flow m i}, Sim horizon v x y → w <+: v →
      Sim horizon v (DeepHandlers.bind x f) (DeepHandlers.bind y g) from this h List.prefix_rfl
  intro v i x y sim
  induction sim with
  | done rel => exact fun ext => step _ ext _ _ rel
  | failed => exact fun _ => .failed
  | cutoff => exact fun _ => .cutoff
  | blocked => exact fun _ => .blocked
  | enter _ ih => exact fun ext => .enter (ih ext)
  | beyond tooFar => exact fun _ => .beyond tooFar
  | unitAsk _ ih => exact fun ext => .unitAsk fun x => ih x ext
  | signal _ ih => exact fun ext => .signal fun x => ih x ext
  | read choose _ ih => exact fun ext => .read choose fun x => ih x (ext.trans (List.prefix_append ..))
  | test v ok _ ih => exact fun ext => .test v ok (ih ext)
  | request argsRel _ ih =>
    exact fun ext => .request argsRel fun z e x y r => ih z e x y r (ext.trans e)
  | create _ ih => exact fun ext => .create (ih ext)
  | transfer _ ih => exact fun ext => .transfer (ih ext)

/-- A matching handler can read more input before supplying the reply, and
the resumed computation can read more again before running the suffix.
Saved arguments and locals have to remain related across both extensions. -/
theorem Sim.lexical {selects : EffectHandlers.Select}
    {start start' : String → List Val → (i : Nat) → Flow (i+1) (i+1)}
    {respond respond' : String → List Val → Val → Nat × Val}
    {finish finish' : String → List Val → Val → Val → Flow d d}
    {t t' : Flow d n} (h : Sim horizon w t t')
    (pre : ∀ z, w <+: z → ∀ key args args', Rels z args args' → ∀ i,
      Sim horizon z (start key args i) (start' key args' i))
    (reply : ∀ z, w <+: z → ∀ key args args', Rels z args args' → ∀ v v', Rel z v v' →
      Rel z (respond key args v).2 (respond' key args' v').2)
    (post : ∀ z, w <+: z → ∀ key args args', Rels z args args' → ∀ v v', Rel z v v' →
      ∀ x x', Rel z x x' → Sim horizon z (finish key args v x) (finish' key args' v' x')) :
    Sim horizon w (HandlerComposition.lexical selects start respond finish t)
      (HandlerComposition.lexical selects start' respond' finish' t') := by
  suffices ∀ {v i} {x y : Flow d i}, Sim horizon v x y → w <+: v →
      Sim horizon v (HandlerComposition.lexical selects start respond finish x)
        (HandlerComposition.lexical selects start' respond' finish' y) from this h List.prefix_rfl
  intro v i x y sim
  induction sim with
  | done rel => exact fun _ => .done rel
  | failed => exact fun _ => .failed
  | cutoff => exact fun _ => .cutoff
  | blocked => exact fun _ => .blocked
  | enter _ ih => exact fun ext => .enter (ih ext)
  | beyond tooFar => exact fun _ => .beyond tooFar
  | unitAsk _ ih => exact fun ext => .unitAsk fun x => ih x ext
  | signal _ ih => exact fun ext => .signal fun x => ih x ext
  | read choose _ ih => exact fun ext => .read choose fun x => ih x (ext.trans (List.prefix_append ..))
  | test v ok _ ih => exact fun ext => .test v ok (ih ext)
  | create _ ih => exact fun ext => .create (ih ext)
  | transfer _ ih => exact fun ext => .transfer (ih ext)
  | @request n v key args args' site site' next next' ra _ ih =>
    intro ext
    cases sel : selects key <;>
      simp only [HandlerComposition.lexical, sel, Bool.false_eq_true, ↓reduceIte]
    · exact .request ra fun z e x y r => ih z e x y r (ext.trans e)
    · refine .create ((pre v ext key args args' ra n).bind ?_)
      intro z e env env' locals
      have r := reply z (ext.trans e) key args args' (ra.mono e) _ _ locals
      refine .transfer ((ih z e _ _ r (ext.trans e)).bind ?_)
      intro u more answer answer' result
      exact post u ((ext.trans e).trans more) key _ _ (ra.mono (e.trans more))
        _ _ (locals.mono more) _ _ result

#print axioms Sim.bind
#print axioms Sim.lexical
end Risp.HandlerGroup.Strings
