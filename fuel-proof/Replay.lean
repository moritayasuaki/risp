import Std

/-! Charged big-step derivations, bounded evaluation and an explicit continuation
machine. Each request contains its input store and each result can include the
post-store. A continuation receives the completed child's answer before selecting
the next child. Fault and timeout have distinct constructors. -/
namespace Risp.Replay

inductive Outcome (A : Type) where
  | ok (value : A)
  | timeout
  | fault
  deriving DecidableEq, Repr

inductive Work (Q A : Type) where
  | done (value : A)
  | fault
  | admin (next : Work Q A)
  | child (request : Q) (resume : A → Work Q A)

variable {Q A : Type} (rule : Q → Work Q A)

def drive (ask : Q → Outcome A) : Work Q A → Outcome A
  | .done a => .ok a
  | .fault => .fault
  | .admin next => drive ask next
  | .child q resume =>
    match ask q with
    | .ok a => drive ask (resume a)
    | .timeout => .timeout
    | .fault => .fault

def bounded : Nat → Q → Outcome A
  | 0, _ => .timeout
  | k+1, q => drive (bounded k) (rule q)

mutual
  inductive Returns : Q → A → Nat → Prop where
    | enter : Finishes (rule q) a h → Returns q a (h+1)
  inductive Finishes : Work Q A → A → Nat → Prop where
    | done : Finishes (.done a) a 0
    | admin : Finishes w a h → Finishes (.admin w) a h
    | child : Returns q a h →
        Finishes (k a) b t → Finishes (.child q k) b (max h t)
end

private theorem drive_iff (ask : Q → Outcome A) (budget : Nat)
    (childLaw : ∀ q a, ask q = .ok a ↔ ∃ h ≤ budget, Returns rule q a h)
    (w : Work Q A) (a : A) :
    drive ask w = .ok a ↔ ∃ h ≤ budget, Finishes rule w a h := by
  induction w generalizing a with
  | done v =>
    constructor
    · intro ok; cases ok; exact ⟨0, Nat.zero_le _, .done⟩
    · rintro ⟨_, _, d⟩; cases d; rfl
  | fault =>
    constructor
    · intro ok; cases ok
    · rintro ⟨_,_,d⟩; cases d
  | admin w ih =>
    constructor
    · intro ok
      obtain ⟨h,fits,d⟩ := (ih a).mp ok
      exact ⟨h,fits,.admin d⟩
    · rintro ⟨h,fits,d⟩
      cases d with
      | admin next => exact (ih a).mpr ⟨_,fits,next⟩
  | child q resume ih =>
    constructor
    · intro ok
      cases eq : ask q with
      | timeout | fault => simp [drive, eq] at ok
      | ok v =>
        obtain ⟨hc, small, dc⟩ := (childLaw q v).mp eq
        obtain ⟨hs, fits, ds⟩ := (ih v a).mp (by simpa [drive, eq] using ok)
        exact ⟨max hc hs, Nat.max_le.mpr ⟨small, fits⟩, .child dc ds⟩
    · rintro ⟨h, fits, d⟩
      cases d with
      | child dc ds =>
        obtain ⟨hc, hs⟩ := Nat.max_le.mp fits
        have ret := (childLaw _ _).mpr ⟨_,hc,dc⟩
        simpa [drive, ret] using (ih _ a).mpr ⟨_,hs,ds⟩

theorem bounded_iff (k : Nat) (q : Q) (a : A) :
    bounded rule k q = .ok a ↔ ∃ h ≤ k, Returns rule q a h := by
  induction k generalizing q a with
  | zero =>
    constructor
    · intro ok; cases ok
    · rintro ⟨h, fits, d⟩; cases d; omega
  | succ k ih =>
    rw [bounded, drive_iff rule _ k ih]
    constructor
    · rintro ⟨h, fits, d⟩; exact ⟨h+1, Nat.succ_le_succ fits, .enter d⟩
    · rintro ⟨_,fits,d⟩; cases d with
      | enter dw => exact ⟨_,Nat.le_of_succ_le_succ fits,dw⟩

theorem monotone {k j : Nat} (le : k ≤ j) {q : Q} {a : A}
    (ok : bounded rule k q = .ok a) : bounded rule j q = .ok a := by
  obtain ⟨h, fits, d⟩ := (bounded_iff rule k q a).mp ok
  exact (bounded_iff rule j q a).mpr ⟨h, Nat.le_trans fits le, d⟩

abbrev Stack (Q A : Type) := List (A → Work Q A)
abbrev Config (Q A : Type) := Work Q A × Stack Q A

inductive Step : Config Q A → Config Q A → Prop where
  | admin : Step (.admin w, s) (w,s)
  | enter : Step (.child q k, s) (rule q, k::s)
  | resume : Step (.done a, k::s) (k a,s)

inductive Steps : Config Q A → Config Q A → Prop where
  | refl : Steps c c
  | next : Step rule a b → Steps b c → Steps a c

private theorem steps_append {x y z : Config Q A} (xy : Steps rule x y) (yz : Steps rule y z) :
    Steps rule x z := by
  induction xy with
  | refl => exact yz
  | next step _ ih => exact .next step (ih yz)

private theorem returns_steps {q : Q} {a : A} {h : Nat} (d : Returns rule q a h) :
    ∀ stack, Steps rule (rule q,stack) (.done a,stack) := by
  refine Returns.rec (motive_1 := fun q v _ _ => ∀ stack, Steps rule (rule q,stack) (.done v,stack))
    (motive_2 := fun w v _ _ => ∀ stack, Steps rule (w,stack) (.done v,stack)) ?_ ?_ ?_ ?_ d
  · intro _ _ _ _ ih; exact ih
  · intro _ _; exact .refl
  · intro _ _ _ _ ih stack; exact .next .admin (ih stack)
  · intro _ _ _ k _ _ _ _ first rest stack
    exact .next .enter (steps_append rule (first (k::stack)) (.next .resume (rest stack)))

inductive Completes (result : A) : Config Q A → Prop where
  | last : Finishes rule w result h → Completes result (w,[])
  | more : Finishes rule w a h → Completes result (k a, s) → Completes result (w,k::s)

private theorem predecessor {x y : Config Q A} (step : Step rule x y) {a : A}
    (ok : Completes rule a y) : Completes rule a x := by
  cases step with
  | resume => exact .more .done ok
  | admin =>
    cases ok with
    | last tail => exact .last (.admin tail)
    | more tail rest => exact .more (.admin tail) rest
  | enter =>
    cases ok with
    | more body remaining =>
      cases remaining with
      | last rest => exact .last (.child (.enter body) rest)
      | more rest later => exact .more (.child (.enter body) rest) later

theorem machine_iff (q : Q) (a : A) :
    Steps rule (rule q, []) (.done a, []) ↔ ∃ h, Returns rule q a h := by
  constructor
  · intro path
    have back {x y : Config Q A} (p : Steps rule x y) : Completes rule a y → Completes rule a x := by
      induction p with
      | refl => exact id
      | next s _ ih => exact fun z => predecessor rule s (ih z)
    cases back path (.last .done) with
    | last dw => exact ⟨_, .enter dw⟩
  · rintro ⟨_,d⟩; exact returns_steps rule d []

theorem replay_sound {k : Nat} {q : Q} {a : A} (ok : bounded rule k q = .ok a) :
    Steps rule (rule q, []) (.done a, []) := by
  obtain ⟨h,_,d⟩ := (bounded_iff rule k q a).mp ok
  exact (machine_iff rule q a).mpr ⟨h,d⟩

private theorem unique_return {q : Q} {v : A} {h : Nat} (d : Returns rule q v h) :
    ∀ {v' h'}, Returns rule q v' h' → v = v' ∧ h = h' := by
  refine Returns.rec
    (motive_1 := fun q v h _ => ∀ {v' h'}, Returns rule q v' h' → v = v' ∧ h = h')
    (motive_2 := fun w v h _ => ∀ {v' h'}, Finishes rule w v' h' → v = v' ∧ h = h')
    ?_ ?_ ?_ ?_ d
  · intro q v h _ ih v' h' d'
    cases d' with
    | enter rest =>
      obtain ⟨rfl,rfl⟩ := ih rest
      exact ⟨rfl,rfl⟩
  · intro v v' h' d'; cases d'; exact ⟨rfl,rfl⟩
  · intro w v h _ ih v' h' d'; cases d' with
    | admin rest => exact ih rest
  · intro q a h k b t _ _ first rest v' h' d'
    cases d' with
    | child dc ds =>
      obtain ⟨rfl,rfl⟩ := first dc
      obtain ⟨rfl,rfl⟩ := rest ds
      exact ⟨rfl,rfl⟩

theorem exact_threshold {q : Q} {a : A} {h : Nat} (d : Returns rule q a h) (k : Nat) :
    bounded rule k q = .ok a ↔ h ≤ k := by
  rw [bounded_iff]
  constructor
  · rintro ⟨_,fits,d'⟩
    exact (unique_return rule d d').2 ▸ fits
  · exact fun fits => ⟨h,fits,d⟩

#print axioms exact_threshold
#print axioms bounded_iff
#print axioms monotone
#print axioms machine_iff
#print axioms replay_sound
end Risp.Replay

namespace Risp.Replay.Scalar

/-! Scalar expressions with resolved local IDs, left-to-right effects, flat
blocks, and recursive, unary word calls. An absent local or ill-typed operand
reaches a fault. Synthetic and ordinary calls share the call rule. -/
inductive Expr where
  | word (v : UInt32)
  | localRead (id : Nat)
  | add (left right : Expr)
  | isZero (e : Expr)
  | ite (test yes no : Expr)
  | store (id : Nat) (rhs : Expr)
  | block (statements : List Expr) (result : Expr)
  | call (name : String) (argument : Expr)

inductive Value where
  | word (n : UInt32)
  | boolean (b : Bool)
  | unit
  deriving DecidableEq, Repr

abbrev Store := List (Nat × Value)
abbrev Request := Expr × Store
abbrev Answer := Value × Store
abbrev Task := Work Request Answer
abbrev Module := String → Option Expr

def blockWork (result : Expr) : List Expr → Store → Task
  | [], env => .child (result,env) .done
  | s::ss, env => .child (s,env) fun (_, env') => blockWork result ss env'

def rule (module : Module) : Request → Task
  | (.word n, env) => .done (.word n,env)
  | (.localRead i, env) =>
    match env.lookup i with
    | some v => .done (v,env)
    | none => .fault
  | (.add a b, env) =>
    .child (a,env) fun
      | (.word x,s) => .child (b,s) fun
        | (.word y,s') => .done (.word (x+y),s')
        | _ => .fault
      | _ => .fault
  | (.isZero a,env) => .child (a,env) fun
    | (.word x,s) => .done (.boolean (x == 0),s)
    | _ => .fault
  | (.ite g y n,env) => .child (g,env) fun
    | (.boolean b,s) => .child ((if b then y else n),s) .done
    | _ => .fault
  | (.store id rhs, env) => .child (rhs,env) fun (v,s) =>
    .admin (.done (.unit,(id,v)::s))
  | (.block ss r,env) => blockWork r ss env
  | (.call name a, env) => .child (a,env) fun
    | (.word x,s) =>
      match module name with
      | some body => .admin (.child (body, [(0,.word x)]) fun (v,_) => .admin (.done (v,s)))
      | none => .fault
    | _ => .fault

def publicRequest (name : String) (input : UInt32) : Request := (.call name (.word input),[])

theorem byRun_returns (m : Module) (name : String) (n v : UInt32) (k : Nat)
    (accepted : bounded (rule m) k (publicRequest name n) = .ok (.word v, [])) :
    Steps (rule m) (rule m (publicRequest name n), []) (.done (.word v, []), []) :=
  replay_sound _ accepted

def examples : Module
  | "inc" => some (.add (.localRead 0) (.word 1))
  | "nested" => some (.call "inc" (.call "inc" (.localRead 0)))
  | "flat" => some (.block [.store 1 (.word 0), .store 2 (.word 1)] (.localRead 0))
  | "order" => some (.block [.store 1 (.localRead 0)]
      (.add (.block [.store 1 (.word 4)] (.localRead 1)) (.localRead 1)))
  | "choose" => some (.ite (.isZero (.localRead 0)) (.word 7) (.add (.add (.word 9) (.word 2)) (.localRead 0)))
  | "forever" => some (.call "forever" (.localRead 0))
  | _ => none

private def trial (name : String) (n : UInt32) (k : Nat) :=
  bounded (rule examples) k (publicRequest name n)

example : trial "flat" 7 4 = .ok (.word 7,[]) := rfl
example : trial "flat" 7 3 = .timeout := rfl
example : trial "nested" 7 5 = .ok (.word 9,[]) := rfl
example : trial "nested" 7 4 = .timeout := rfl
example : trial "order" 0 6 = .ok (.word 8,[]) := rfl
example : trial "order" 0 5 = .timeout := rfl
example : trial "choose" 0 4 = .ok (.word 7,[]) := rfl
example : trial "choose" 1 4 = .timeout := rfl
example : trial "choose" 1 5 = .ok (.word 12,[]) := rfl

theorem forever_times_out (input : UInt32) (k : Nat) :
    trial "forever" input k = .timeout := by
  let body := Expr.call "forever" (.localRead 0)
  let inner : Store := [(0,.word input)]
  have step (arg : Expr) (s : Store) (j : Nat)
      (argOk : bounded (rule examples) j (arg,s) = .ok (.word input,s))
      (bodyTimeout : bounded (rule examples) j (body,inner) = .timeout) :
      bounded (rule examples) (j+1) (.call "forever" arg,s) = .timeout := by
    rw [bounded]
    change drive _ (.child (arg,s) _) = _
    rw [drive, argOk]
    change drive _ (.admin (.child (body,inner) _)) = _
    rw [drive, drive, bodyTimeout]
  have loopTimeout (j : Nat) : bounded (rule examples) j (body,inner) = .timeout := by
    induction j with
    | zero => rfl
    | succ j ih =>
      cases j with
      | zero => rfl
      | succ j => exact step _ _ _ (by rfl) ih
  cases k with
  | zero => rfl
  | succ k =>
    cases k with
    | zero => rfl
    | succ j => exact step _ _ _ (by rfl) (loopTimeout _)

#print axioms byRun_returns
#print axioms forever_times_out
end Risp.Replay.Scalar
