import FlowSafety

namespace Risp.Loans

open Risp.Flow

structure Footprint where
  place : Place
  unique : Bool

inductive Event (H : Type) where
  | pass
  | owner (target : Place) (exclusive : Bool)
  | issue (id : H) (target : Place)
  | use (id : H) (write : Bool)
  | dispatch (pins : List H)

structure Program (nodes handles : Nat) where
  table : Fin handles → Footprint
  event : Fin nodes → Event (Fin handles)
  succ : Fin nodes → List (Fin nodes)
  entry : Fin nodes

def uses [DecidableEq H] : Event H → H → Bool
  | .use k _, g => k == g
  | .dispatch pins, g => pins.contains g
  | _, _ => false

def defines [DecidableEq H] : Event H → H → Bool
  | .issue k _, g => k == g
  | _, _ => false

def within (a b : Place) : Bool := a.root == b.root && b.fields.isPrefixOf a.fields

private theorem within_spec (a b : Place) : within a b = true ↔ Within a b := by
  simp [within, Within, List.isPrefixOf_iff_prefix]

def allowed (p q : Place) (exclusive unique : Bool) : Bool :=
  !((within p q || within q p) && (exclusive || unique))

private theorem allowed_spec {p q : Place} {exc uni : Bool} (h : allowed p q exc uni = true)
    (overlap : Overlap p q) : exc = false ∧ uni = false := by
  rcases overlap with either | either
  · have := (within_spec _ _).2 either
    simpa [allowed,this] using h
  · have := (within_spec _ _).2 either
    simpa [allowed,this] using h

abbrev Liveness (n h : Nat) := Fin n → Fin h → Bool

def Program.infer (p : Program n h) : Liveness n h := Id.run do
  let mut table : Vector (Vector Bool h) n := Vector.replicate n (Vector.replicate h false)
  for _ in [:n] do
    let old := table
    table := Vector.ofFn fun i => Vector.ofFn fun g =>
      uses (p.event i) g || (!defines (p.event i) g && (p.succ i).any (fun j => old[j][g]))
  return fun i g => table[i][g]

/-- Every access conflicts against the caller-side static footprint. Only
the protecting identity of a handle access exempts itself. -/
def legal (p : Program n h) (live : Fin h → Bool) (e : Event (Fin h)) : Bool :=
  let access := fun (place : Place) (exclusive : Bool) (authority : Option (Fin h)) =>
    decide (∀ g, live g = true → some g ≠ authority →
      allowed place (p.table g).place exclusive (p.table g).unique = true)
  match e with
  | .pass => true
  | .owner place exclusive => access place exclusive none
  | .issue id target => within target (p.table id).place &&
      access (p.table id).place (p.table id).unique none
  | .use id write => (!write || (p.table id).unique) &&
      access (p.table id).place write (some id)
  | .dispatch pins => pins.all fun g => !(p.table g).unique

/-- Independently validate the computed use/def solution, every root/handle access,
and the initial assumption that all handles are introduced by explicit issuance. -/
def Program.validate (p : Program n h) (live : Liveness n h) : Bool :=
  decide (∀ g, live p.entry g = false) &&
  decide (∀ i g, live i g =
    (uses (p.event i) g || (!defines (p.event i) g && (p.succ i).any (fun j => live j g)))) &&
  decide (∀ i, legal p (live i) (p.event i) = true)

def Program.check (p : Program n h) : Option (Liveness n h) :=
  let solution := p.infer
  if p.validate solution then some solution else none

abbrev Handles (h : Nat) := Fin h → Option Place

/-- Updating a place invalidates stale overlapping descriptors. The authorized
writer retains its own descriptor. The monitor gets actual addresses and never
consults the checker or its liveness solution. -/
def invalidate (env : Handles h) (target : Place) (auth : Option (Fin h)) : Handles h :=
  fun g =>
    if some g = auth then env g else
    match env g with
    | none => none
    | some q => if within q target || within target q then none else some q

inductive Step : Event (Fin h) → Handles h → Handles h → Prop where
  | pass : Step .pass env env
  | ownerRead : Step (.owner p false) env env
  | ownerWrite : Step (.owner p true) env (invalidate env p none)
  | issue : Step (.issue g target) env (fun k => if k = g then some target else env k)
  | read (issued : env g = some target) : Step (.use g false) env env
  | write (issued : env g = some target) : Step (.use g true) env (invalidate env target (some g))
  | dispatch (pinsReady : ∀ g ∈ pins, ∃ target, env g = some target) : Step (.dispatch pins) env env

def Intact (p : Program n h) (live : Fin h → Bool) (env : Handles h) : Prop :=
  ∀ g, live g = true → ∃ target, env g = some target ∧ Within target (p.table g).place

private theorem untouched (env : Handles h) (atPlace q : Place) (auth : Option (Fin h))
    (he : env g = some q) (disjoint : ¬ Overlap atPlace q) :
    invalidate env atPlace auth g = some q := by
  have h₁ : within atPlace q = false := by
    cases hw : within atPlace q with
    | false => rfl
    | true => exact False.elim (disjoint (.inl ((within_spec _ _).1 hw)))
  have h₂ : within q atPlace = false := by
    cases hw : within q atPlace with
    | false => rfl
    | true => exact False.elim (disjoint (.inr ((within_spec _ _).1 hw)))
  simp [invalidate,he,h₁,h₂]

theorem checker_parts {p : Program n h} (good : p.check = some live) :
    (∀ g, live p.entry g = false) ∧
    (∀ i g, live i g =
     (uses (p.event i) g || (!defines (p.event i) g && (p.succ i).any (fun j => live j g)))) ∧
    (∀ i, legal p (live i) (p.event i) = true) := by
  simp only [Program.check] at good
  split at good
  · rename_i checked
    cases good
    simpa [Program.validate, and_assoc] using checked
  · contradiction

private theorem live_use {p : Program n h} (good : p.check = some live)
    (use : uses (p.event i) g = true) : live i g = true := by
  simp [(checker_parts good).2.1 i g,use]

private theorem live_earlier {p : Program n h} (good : p.check = some live)
    (edge : j ∈ p.succ i) (later : live j g = true) (noIssue : defines (p.event i) g = false) :
    live i g = true := by
  have found : (p.succ i).any (fun k => live k g) = true := List.any_eq_true.mpr ⟨j,edge,later⟩
  simp [(checker_parts good).2.1 i g,noIssue,found]

theorem loan_progress {p : Program n h} (good : p.check = some live)
    (ok : Intact p (live i) env) : ∃ next, Step (p.event i) env next := by
  cases hOp : p.event i with
  | pass => exact ⟨_, .pass⟩
  | owner q exc =>
    cases exc with
    | false => exact ⟨_,.ownerRead⟩
    | true => exact ⟨_,.ownerWrite⟩
  | issue => exact ⟨_,.issue⟩
  | use g write =>
    have used : uses (p.event i) g = true := by simp [hOp, uses]
    obtain ⟨q,hq,_⟩ := ok g (live_use good used)
    cases write with
    | false => exact ⟨_,.read hq⟩
    | true => exact ⟨_,.write hq⟩
  | dispatch pins =>
    refine ⟨_,.dispatch (fun g mem => ?_)⟩
    have used : uses (p.event i) g = true := by simp [hOp,uses,mem]
    obtain ⟨q,hq,_⟩ := ok g (live_use good used)
    exact ⟨q,hq⟩

private theorem legal_write_disjoint {p : Program n h} {live : Fin h → Bool}
    (ga : live g = true) (hq : Within q (p.table g).place) (hp : Within actual footprint)
    (permit : ∀ k, live k = true → some k ≠ auth →
      allowed footprint (p.table k).place true (p.table k).unique = true)
    (other : some g ≠ auth) : ¬ Overlap actual q := by
  intro clash
  exact Bool.noConfusion ((allowed_spec (permit g ga other) (footprint_overlap hp hq clash)).1)

theorem loan_preservation {p : Program n h} (good : p.check = some live)
    (edge : j ∈ p.succ i) (ok : Intact p (live i) env) (step : Step (p.event i) env next) :
    Intact p (live j) next := by
  intro g later
  have legalHere := (checker_parts good).2.2 i
  generalize he : p.event i = e at step legalHere
  have earlier (h : defines e g = false) := live_earlier good edge later (he ▸ h)
  cases step with
  | pass | ownerRead | read | dispatch => exact ok g (earlier rfl)
  | ownerWrite =>
    rename_i target
    have prev := earlier rfl
    obtain ⟨q,hq,inside⟩ := ok g prev
    simp only [legal, decide_eq_true_eq] at legalHere
    have refl : Within target target := ⟨rfl,List.prefix_refl _⟩
    have sep := legal_write_disjoint prev inside refl legalHere (by simp)
    exact ⟨q,untouched _ _ _ _ hq sep,inside⟩
  | issue =>
    rename_i issued target
    by_cases eq : g = issued
    · subst g
      refine ⟨target,by simp,?_⟩
      simp only [legal,Bool.and_eq_true] at legalHere
      exact (within_spec ..).1 legalHere.1
    · have prev := earlier (by simp [defines,Ne.symm eq])
      simpa [eq] using ok g prev
  | write hUse =>
    rename_i target id
    have prev := earlier rfl
    obtain ⟨q,hq,inside⟩ := ok g prev
    by_cases eq : id = g
    · subst id
      exact ⟨q,by simp [invalidate,hq],inside⟩
    · have atId : live i id = true := live_use good (by simp [he,uses])
      obtain ⟨t,ht,withinTarget⟩ := ok id atId
      have eqTarget : t = target := Option.some.inj (ht.symm.trans hUse)
      subst t
      simp only [legal,Bool.and_eq_true,decide_eq_true_eq] at legalHere
      have sep := legal_write_disjoint prev inside withinTarget legalHere.2 (by simpa using Ne.symm eq)
      exact ⟨q,untouched _ _ _ _ hq sep,inside⟩

inductive Reach (p : Program n h) : Fin n → Handles h → Prop where
  | start : Reach p p.entry (fun _ => none)
  | step : Reach p i env → j ∈ p.succ i → Step (p.event i) env next → Reach p j next

theorem checked_loans_safe {p : Program n h} (checked : p.check = some live) (path : Reach p i env) :
    Intact p (live i) env ∧ ∃ next, Step (p.event i) env next := by
  have ok : Intact p (live i) env := by
    induction path with
    | start => intro g liveAt; simp [(checker_parts checked).1 g] at liveAt
    | step _ edge st ih => exact loan_preservation checked edge ih st
  exact ⟨ok,loan_progress checked ok⟩

def Compatible (p : Program n h) (live : Fin h → Bool) : Prop :=
  ∀ a b, a ≠ b → live a = true → live b = true →
    Overlap (p.table a).place (p.table b).place →
    (p.table a).unique = false ∧ (p.table b).unique = false

private theorem issue_compatible {p : Program n h} (good : p.check = some live)
    (edge : j ∈ p.succ i) (issue : p.event i = .issue a target)
    (different : a ≠ b) (otherLive : live j b = true)
    (overlap : Overlap (p.table a).place (p.table b).place) :
    (p.table a).unique = false ∧ (p.table b).unique = false := by
  have earlier := live_earlier good edge otherLive (by simp [issue,defines,different])
  have perm := (checker_parts good).2.2 i
  simp only [issue,legal,Bool.and_eq_true,decide_eq_true_eq] at perm
  exact allowed_spec (perm.2 b earlier (by simp)) overlap

theorem live_authorities_compatible {p : Program n h} (good : p.check = some live)
    (path : Reach p i env) : Compatible p (live i) := by
  induction path with
  | start =>
    intro a b _ la
    simp [(checker_parts good).1 a] at la
  | @step i _ j _ _ edge _ before =>
    intro a b different la lb overlap
    cases he : p.event i with
    | issue id target =>
      by_cases ea : id = a
      · subst id
        exact issue_compatible good edge he different lb overlap
      by_cases eb : id = b
      · subst id
        exact (issue_compatible good edge he (Ne.symm different) la overlap.symm).symm
      exact before a b different
        (live_earlier good edge la (by simp [he,defines,ea]))
        (live_earlier good edge lb (by simp [he,defines,eb])) overlap
    | _ =>
      exact before a b different (live_earlier good edge la (by simp [he,defines]))
        (live_earlier good edge lb (by simp [he,defines])) overlap

private def twoHandles (exclusive : Bool) (middle : Event (Fin 2)) (useLast : Bool) : Program 5 2 :=
  let left : Place := ⟨0,[false]⟩
  let right : Place := ⟨0,[true]⟩
  { table := fun g => if g.val == 0 then ⟨left,exclusive⟩ else ⟨right,false⟩
    event := fun n => match n.val with
      | 0 => .issue 0 left
      | 1 => .issue 1 right
      | 2 => middle
      | 3 => if useLast then .use 0 false else .pass
      | _ => .dispatch [1]
    succ := fun n => if h : n.val + 1 < 5 then [⟨n.val+1,h⟩] else []
    entry := 0 }

#guard (twoHandles false (.owner ⟨0,[false]⟩ false) true).check.isSome
#guard (twoHandles true (.owner ⟨0,[false]⟩ false) true).check.isNone
#guard (twoHandles true (.use 0 true) true).check.isSome
#guard (twoHandles true (.owner ⟨0,[false]⟩ true) false).check.isSome
#guard (twoHandles true (.owner ⟨0,[true]⟩ true) false).check.isNone

#print axioms checked_loans_safe
#print axioms live_authorities_compatible

end Risp.Loans
