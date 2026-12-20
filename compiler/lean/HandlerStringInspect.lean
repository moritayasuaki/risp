import HandlerStringFlow

/-!
A successful structural inspection returns the highest call-entry level
on any feasible path. The read counter and comparison facts are local
to each branch. No execution horizon or inspection limit is supplied.
-/
namespace Risp.HandlerGroup.Strings
open DeepHandlers (Flow)
open List

private def both (k : Bool → Option Nat) : Option Nat :=
  (k false).bind fun left => (k true).map (max left)

private def Within (horizon : Nat) : Option Nat → Prop
  | none => False
  | some depth => depth ≤ horizon

private theorem marked_ok {k : Option Nat} {level horizon : Nat}
    (ok : Within horizon (k.map (max level))) : level ≤ horizon ∧ Within horizon k := by
  cases k with
  | none => contradiction
  | some d => exact Nat.max_le.mp ok

private theorem both_ok {k : Bool → Option Nat} {horizon : Nat}
    (ok : Within horizon (both k)) (b : Bool) : Within horizon (k b) := by
  unfold both at ok
  cases eq : k false with
  | none => rw [eq] at ok; contradiction
  | some d =>
    rw [eq, Option.bind_some] at ok
    have h := marked_ok ok
    cases b
    · rw [eq]
      exact h.1
    · exact h.2

variable (possible : Facts → Bool)

private def inspect (t : Flow d n) (fresh : Nat) (fs : Facts) : Option Nat :=
  match t with
  | .done _ => some 0
  | .failed _ | .cutoff | .request .. => none
  | .create _ next | .transfer _ _ next => inspect next fresh fs
  | .ask (.print _) next _ => inspect (next ()) fresh fs
  | .ask .readLine next _ => inspect (next (variableText fresh)) (fresh+1) fs
  | .ask .signalPending next _ => both (fun b => inspect (next b) fresh fs)
  | .ask (.sleepMs ms) next (some level) =>
    if ms == 0 then (inspect (next ()) fresh fs).map (max level) else none
  | .ask (.pathWithin a b) next _ =>
    both fun v =>
      let path := (a,b,v)::fs
      if possible path then inspect (next v) fresh path else some 0
  | .ask .. => none

/-- All facts on the path hold for every future extension. Earlier
comparisons cannot become invalid when another read allocates a name. -/
private def ValidPath (w : World) (fs : Facts) := ∀ z, w <+: z → Holds z fs

private theorem inspect_sound (sound : ∀ {w fs}, Holds w fs → possible fs = true)
    {w : World} {t t' : Flow d n} {horizon : Nat} (sim : Sim horizon w t t') {fs : Facts}
    (valid : ValidPath w fs) (ok : Within horizon (inspect possible t' w.length fs)) :
    GuardFree t := by
  induction sim generalizing fs with
  | done => trivial
  | failed | cutoff | request | blocked => contradiction
  | create _ ih | transfer _ ih => exact ih valid ok
  | enter _ ih =>
    rw [inspect, if_pos (by rfl)] at ok
    exact ih valid (marked_ok ok).2
  | beyond tooFar =>
    rw [inspect, if_pos (by rfl)] at ok
    exact False.elim (Nat.not_lt_of_ge (marked_ok ok).1 tooFar)
  | unitAsk _ ih => exact fun x => ih x valid ok
  | @read _ w _ _ next _ _ choose _ ih =>
    intro x
    apply ih x (fs := fs)
    · exact fun z ext => valid z ((prefix_append ..).trans ext)
    · rw [inspect] at ok
      simpa only [length_append, length_cons, length_nil] using ok
  | signal _ ih =>
    rw [inspect] at ok
    exact fun x => ih x valid (both_ok ok x)
  | @test _ w _ a b _ _ v real _ ih =>
    have kept : ValidPath w ((a,b,v)::fs) := by
      intro z ext f mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact real z ext
      · exact valid z ext f mem
    rw [inspect] at ok
    have hit := both_ok ok v
    simp only [sound (kept w prefix_rfl), ↓reduceIte] at hit
    exact ih kept hit

def height (t : Flow 0 0) := inspect possible t 0 []

theorem height_sound (sound : ∀ {w fs}, Holds w fs → possible fs = true)
    {t t' : Flow 0 0} {horizon depth : Nat} (sim : Sim horizon [] t t')
    (ok : height possible t' = some depth) (le : depth ≤ horizon) : GuardFree t := by
  apply inspect_sound possible sound sim (fs := []) (fun _ _ _ mem => by contradiction)
  change Within horizon (height possible t')
  rw [ok]
  exact le

/-- The explicit depth checker produces unmarked trees. -/
def check (t : Flow 0 0) := height possible t == some 0

theorem check_sound (sound : ∀ {w fs}, Holds w fs → possible fs = true)
    {t t' : Flow 0 0} (sim : Sim 0 [] t t') (ok : check possible t' = true) :
    GuardFree t :=
  height_sound possible sound sim (eq_of_beq ok) (Nat.le_refl _)

#print axioms height_sound
#print axioms check_sound
end Risp.HandlerGroup.Strings
