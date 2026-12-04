import Std

namespace Risp.LastUse

/-- Resolved instructions. Word arithmetic is the machine's wrapping UInt32 arithmetic. -/
inductive Op where
  | literal (n : UInt32) | root | slot (index : Nat) | read
  | borrow | touch | add | bind | write
  deriving Repr, DecidableEq

def liveBefore : Op → Bool → Bool
  | .borrow, _ => false
  | .read, _ | .touch, _ => true
  | _, after => after

def live : List Op → Bool
  | [] => false
  | i :: rest => liveBefore i (live rest)

structure Shape where
  depth : Nat
  count : Nat
  issued : Bool
  deriving DecidableEq, Repr

/-- Reject stack underflow, an invalid local, invalid scope or a conflicting write. -/
def advance (s : Shape) (i : Op) (after : Bool) : Option Shape :=
  let push := some { s with depth := s.depth + 1 }
  match i with
  | .literal _ | .root => push
  | .slot n => if n < s.count then push else none
  | .read => if s.issued then push else none
  | .touch => if s.issued then some s else none
  | .borrow => if s.issued then none else some { s with issued := true }
  | .write => if s.depth > 0 && !after then some { s with depth := s.depth - 1 } else none
  | .add => if s.depth ≥ 2 then some { s with depth := s.depth - 1 } else none
  | .bind => if s.depth > 0 then some { s with depth := s.depth - 1, count := s.count + 1 }
             else none

def checks : List Op → Shape → Bool
  | [], s => s.depth == 1
  | i :: rest, s =>
    match advance s i (live rest) with
    | some t => checks rest t
    | none => false

structure State where
  word : UInt32
  epoch : Nat := 0
  loan : Option (Nat × UInt32) := none
  stack : List UInt32 := []
  locals : List UInt32 := []
  deriving Repr

def shape (s : State) : Shape := ⟨s.stack.length, s.locals.length, s.loan.isSome⟩

def fresh (s : State) (needed : Bool) : Prop :=
  needed = true → s.loan = some (s.epoch, s.word)

/-- The runtime checks the handle's epoch at use. It has no access to future instructions. -/
def step (i : Op) (s : State) : Option State :=
  let push := fun w => some { s with stack := w :: s.stack }
  let valid := s.loan.map Prod.fst == some s.epoch
  match i with
  | .literal n => push n
  | .root => push s.word
  | .slot n => s.locals[n]?.bind push
  | .read => if valid then push s.word else none
  | .touch => if valid then some s else none
  | .borrow => some { s with loan := some (s.epoch, s.word) }
  | .add =>
    match s.stack with
    | b :: a :: rest => some { s with stack := (a + b) :: rest }
    | _ => none
  | .bind =>
    match s.stack with
    | w :: rest => some { s with stack := rest, locals := s.locals ++ [w] }
    | [] => none
  | .write =>
    match s.stack with
    | w :: rest => some { s with word := w, epoch := s.epoch + 1, stack := rest }
    | [] => none

def execute : List Op → State → Option UInt32
  | [], s => match s.stack with
             | [w] => some w
             | _ => none
  | i :: rest, s => (step i s).bind (execute rest)

/-- Static success supplies each concrete operand and the invariant for the next point. -/
theorem step_safe (s : State) (i : Op) (after : Bool) (t : Shape)
    (typed : advance (shape s) i after = some t) (ok : fresh s (liveBefore i after)) :
    ∃ u, step i s = some u ∧ shape u = t ∧ fresh u after := by
  rcases s with ⟨w, e, q, ws, ls⟩
  cases i with
  | slot n =>
    by_cases bound : n < ls.length
    · simp_all [step, advance, fresh, liveBefore, shape]
    · simp_all [advance, shape]
  | add =>
    cases ws with
    | nil => simp [advance, shape] at typed
    | cons b rest =>
      cases rest <;> simp_all [step, advance, fresh, liveBefore, shape]
  | bind => cases ws <;> simp_all [step, advance, fresh, liveBefore, shape]
  | write => cases after <;> cases ws <;> simp_all [step, advance, fresh, liveBefore, shape]
  | borrow => cases q <;> simp_all [step, advance, fresh, liveBefore, shape]
  | read | touch =>
    have hq : q = some (e, w) := ok rfl
    subst q
    simp_all [step, advance, fresh, liveBefore, shape]
  | literal | root => simp_all [step, advance, fresh, liveBefore, shape]

theorem run_safe (ops : List Op) (s : State) (typed : checks ops (shape s) = true)
    (ok : fresh s (live ops)) : ∃ w, execute ops s = some w := by
  induction ops generalizing s with
  | nil =>
    rcases s with ⟨_, _, _, stack, _⟩
    cases stack with
    | nil => simp [checks, shape] at typed
    | cons w rest =>
      have hr : rest = [] := by simpa [checks, shape] using typed
      simp [execute, hr]
  | cons i rest ih =>
    cases h : advance (shape s) i (live rest) with
    | none => simp [checks, h] at typed
    | some t =>
      obtain ⟨u, hu, ht, hok⟩ := step_safe s i (live rest) t h ok
      have typed' : checks rest (shape u) = true := by simpa [checks, h, ht] using typed
      simpa [execute, hu] using ih u typed' hok

/-- A backward pass annotates each instruction with liveness at its successor. -/
def annotate : List Op → Bool × List (Op × Bool)
  | [] => (false, [])
  | i :: rest =>
    let (next, tail) := annotate rest
    (liveBefore i next, (i, next) :: tail)

private theorem annotate_live (ops : List Op) : (annotate ops).1 = live ops := by
  induction ops with
  | nil => rfl
  | cons i rest ih => simp [annotate, live, ih]

def checkAnnotated : List (Op × Bool) → Shape → Bool
  | [], s => s.depth == 1
  | (i, after) :: rest, s =>
    match advance s i after with
    | none => false
    | some t => checkAnnotated rest t

private theorem checkAnnotated_eq (ops : List Op) (s : Shape) :
    checkAnnotated (annotate ops).2 s = checks ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih =>
    simp only [annotate, annotate_live, checkAnnotated, checks]
    split <;> simp_all

def accepted (ops : List Op) : Bool :=
  let (atEntry, annotated) := annotate ops
  !atEntry && checkAnnotated annotated ⟨0, 0, false⟩

/-- Run a finite instruction prefix without imposing the singleton-stack exit condition. -/
def prefixState : List Op → State → Option State
  | [], s => some s
  | i :: rest, s => (step i s).bind (prefixState rest)

private theorem prefix_from (pre post : List Op) (s : State)
    (typed : checks (pre ++ post) (shape s) = true) (ok : fresh s (live (pre ++ post))) :
    ∃ u, prefixState pre s = some u ∧ checks post (shape u) = true ∧ fresh u (live post) := by
  induction pre generalizing s with
  | nil => exact ⟨s, rfl, typed, ok⟩
  | cons i rest ih =>
    cases h : advance (shape s) i (live (rest ++ post)) with
    | none => simp [checks, h] at typed
    | some t =>
      obtain ⟨u, hu, ht, hok⟩ := step_safe s i (live (rest ++ post)) t h ok
      have typed' : checks (rest ++ post) (shape u) = true := by
        simpa [checks, h, ht] using typed
      simpa [prefixState, hu] using ih u typed' hok

/-- At every cut the entire prefix executed, and any still-live loan has its original
epoch and word. The remaining instructions pass their checks in the actual state. -/
theorem last_use_prefix_safety (pre post : List Op) (w : UInt32)
    (h : accepted (pre ++ post) = true) :
    ∃ u, prefixState pre {word := w} = some u ∧ checks post (shape u) = true ∧ fresh u (live post) := by
  simp [accepted, annotate_live, checkAnnotated_eq] at h
  exact prefix_from pre post _ h.2 (by simp [fresh, h.1])

/-- Every accepted resolved program from an initialized root finishes with one word. -/
theorem last_use_safety (ops : List Op) (w : UInt32) (h : accepted ops = true) :
    ∃ result, execute ops {word := w} = some result := by
  simp [accepted, annotate_live, checkAnnotated_eq] at h
  exact run_safe ops _ h.2 (by simp [fresh, h.1])

#print axioms step_safe
#print axioms last_use_prefix_safety
#print axioms last_use_safety

end Risp.LastUse
