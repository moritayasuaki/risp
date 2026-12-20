import HandlerExtension

/-!
Inspect the entire concrete interaction tree by structural recursion.
Host errors finish a run. A successful host reply must always lead to a
guard-free continuation. The symbolic inspector handles text replies.
-/
namespace Risp.HandlerGroup

open DeepHandlers (Flow)
open IOEffects (Request Reply)
open HandlerRecursion (Total)

/-- Direct inspection enumerates only exhaustive reply domains. -/
private def allReplies : (q : Request) → (Reply q → Bool) → Bool
  | .print _, k | .eprint _, k | .writeFile .., k
  | .copyFile .., k | .renamePath .., k | .removeFile _, k
  | .makeDir _, k | .removeDir _, k | .writeFileBytes .., k
  | .writeStdoutBytes _, k | .writeStderrBytes _, k
  | .sleepMs _, k | .appendFile .., k | .replaceCopy .., k => k ()
  | .signalPending, k | .pathWithin .., k => k false && k true
  | _, _ => false

private theorem allReplies_sound {q : Request} {k : Reply q → Bool}
    (ok : allReplies q k = true) : ∀ x, k x = true := by
  have unit_ok (f : Unit → Bool) (h : f () = true) : ∀ x, f x = true := fun _ => h
  have bool_ok (f : Bool → Bool) (h : (f false && f true) = true) : ∀ x, f x = true := by
    obtain ⟨no,yes⟩ := Bool.and_eq_true_iff.mp h
    rintro (_|_) <;> assumption
  cases q <;> first | contradiction | exact unit_ok k ok | exact bool_ok k ok

/-- Each recursive step visits an immediate subtree. In particular, asking
for both signal outcomes neither bounds nor consumes another path. -/
def finishes (t : Flow d n) : Bool :=
  match t with
  | .done _ => true
  | .failed _ | .cutoff | .request .. => false
  | .create _ next | .transfer _ _ next => finishes next
  | .ask q next _ => allReplies q (fun r => finishes (next r))

theorem finishes_guard_free {t : Flow d n} (cert : finishes t = true) : GuardFree t := by
  induction t with
  | done => trivial
  | cutoff | request | failed => contradiction
  | create _ _ ih | transfer _ _ _ ih => exact ih cert
  | ask q next _ ih =>
    exact fun r => ih r (allReplies_sound (q := q) (k := fun x => finishes (next x)) cert r)

theorem GuardFree.total {t : Flow d n} (safe : GuardFree t) : Total t := by
  induction t with
  | done | failed => trivial
  | cutoff | request => contradiction
  | create _ _ ih | transfer _ _ _ ih => exact ih safe
  | ask _ _ _ ih => exact fun r => ih r (safe r)

theorem finishes_total {t : Flow d n} (cert : finishes t = true) : Total t :=
  (finishes_guard_free cert).total

#print axioms finishes_guard_free
#print axioms finishes_total
end Risp.HandlerGroup
