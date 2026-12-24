import HandlerSCTSelectEncoding

/-!
Composition on framed bit strings for the finite-stack code model.
The first component carries a delimiter. The second uses the rest of
the input verbatim. All programs finish with clean scratch stacks.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Stack
open SingleTime

def pair (a b : Bits) := frame a b

theorem pair_length (a b : Bits) : (pair a b).length = 2*a.length + 1 + b.length := by
  unfold pair
  induction a with
  | nil => simp [frame];omega
  | cons x xs ih =>
    rw [frame,List.length_cons,List.length_cons,ih,List.length_cons]
    omega

private def linear (k b : Nat) : Poly := .add (.mul (.num k) .arg) (.num b)

/-- Duplicate the input using the existing program for running a
worker while retaining a framed copy of its input. -/
theorem dup :
    ∃ program : Code, ∃ p : Poly, ∀ a : Bits,
      ∃ t, Run program a (pair a a) t ∧ t ≤ p.atN a.length := by
  refine ⟨paired .skip,linear 19 9,fun a => ⟨_,paired_run (p := .skip) .skip,?_⟩⟩
  simp only [linear,Poly.atN]
  omega

private def regs (x y z : Bits) : Stacks
  | 0 => x
  | 1 => y
  | 2 => z
  | _+3 => []

private theorem blank (x : Bits) : SingleTime.start x = regs x [] [] := by
  funext i
  match i with
  | 0 | 1 | 2 | _+3 => rfl

variable {x y z : Bits}

private theorem put0 (w : Bits) : put (regs x y z) 0 w = regs w y z := by
  funext i
  match i with
  | 0 | 1 | 2 | _+3 => rfl

private theorem put1 (w : Bits) : put (regs x y z) 1 w = regs x w z := by
  funext i
  match i with
  | 0 | 1 | 2 | _+3 => rfl

private theorem put2 (w : Bits) : put (regs x y z) 2 w = regs x y w := by
  funext i
  match i with
  | 0 | 1 | 2 | _+3 => rfl

private theorem push0 (b : Bool) : Exec (.push 0 b) (regs x y z) (regs (b::x) y z) 1 := by
  have h := Exec.push (m := regs x y z) (i := 0) (b := b)
  rw [put0] at h
  exact h

private theorem push1 (b : Bool) : Exec (.push 1 b) (regs x y z) (regs x (b::y) z) 1 := by
  have h := Exec.push (m := regs x y z) (i := 1) (b := b)
  rw [put1] at h
  exact h

private theorem push2 (b : Bool) : Exec (.push 2 b) (regs x y z) (regs x y (b::z)) 1 := by
  have h := Exec.push (m := regs x y z) (i := 2) (b := b)
  rw [put2] at h
  exact h

private theorem pop0 (b : Bool) : Exec (.pop 0) (regs (b::x) y z) (regs x y z) 1 := by
  have h := Exec.pop (m := regs (b::x) y z) (i := 0)
  rw [put0] at h
  exact h

private theorem pop1 (b : Bool) : Exec (.pop 1) (regs x (b::y) z) (regs x y z) 1 := by
  have h := Exec.pop (m := regs x (b::y) z) (i := 1)
  rw [put1] at h
  exact h

private theorem pop2 (b : Bool) : Exec (.pop 2) (regs x y (b::z)) (regs x y z) 1 := by
  have h := Exec.pop (m := regs x y (b::z)) (i := 2)
  rw [put2] at h
  exact h

private def move (i j : Nat) := Code.branch i (some true)
  (.seq (.pop i) (.push j true)) (.seq (.pop i) (.push j false))

private theorem move01 (b : Bool) : Exec (move 0 1) (regs (b::x) y z) (regs x (b::y) z) 4 := by
  cases b
  · exact .no (by simp [regs]) (.seq (pop0 false) (push1 false))
  exact .yes rfl (.seq (pop0 true) (push1 true))

private def read := Code.loop 0 (some false) (.seq (.pop 0) (move 0 1))
private def splitPair := Code.seq read (.pop 0)

private theorem read_run (a b y : Bits) :
    Exec read (regs (frame a b) y []) (regs (false::b) (a.reverse ++ y) []) (7*a.length+1) := by
  induction a generalizing y with
  | nil => exact .stop rfl
  | cons q qs ih =>
    rw [frame,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.mul_succ,show 7*qs.length+7+1 = 6+(7*qs.length+1)+1 by omega]
    exact .more (by simp [regs]) (.seq (pop0 true) (move01 q)) (ih _)

private theorem split_run (a b : Bits) :
    Exec splitPair (SingleTime.start (pair a b)) (regs b a.reverse []) (7*a.length+3) := by
  have run := read_run a b []
  rw [List.append_nil] at run
  rw [blank]
  have step := Exec.seq run (pop0 false)
  exact step

private def reverse (i j : Nat) := Code.loop i none (move i j)

private theorem restore (x y z : Bits) :
    Exec (reverse 1 0) (regs x y z) (regs (y.reverse ++ x) [] z) (5*y.length+1) := by
  induction y generalizing x with
  | nil => exact .stop rfl
  | cons b bs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.mul_succ,
      show 5*bs.length+5+1 = 4+(5*bs.length+1)+1 by omega]
    cases b
    · exact .more (by simp [regs]) (.no (by simp [regs]) (.seq (pop1 false) (push0 false))) (ih _)
    exact .more (by simp [regs]) (.yes rfl (.seq (pop1 true) (push0 true))) (ih _)

private theorem save (x y z : Bits) :
    Exec (reverse 0 2) (regs x y z) (regs [] y (x.reverse ++ z)) (5*x.length+1) := by
  induction x generalizing z with
  | nil => exact .stop rfl
  | cons b bs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.mul_succ,
      show 5*bs.length+5+1 = 4+(5*bs.length+1)+1 by omega]
    cases b
    · exact .more (by simp [regs]) (.no (by simp [regs]) (.seq (pop0 false) (push2 false))) (ih _)
    exact .more (by simp [regs]) (.yes rfl (.seq (pop0 true) (push2 true))) (ih _)

private def clear (i : Nat) := Code.loop i none (.pop i)

private theorem clear0 (x : Bits) :
    Exec (clear 0) (regs x y z) (regs [] y z) (2*x.length+1) := by
  induction x with
  | nil => exact .stop rfl
  | cons b bs ih =>
    rw [List.length_cons,Nat.mul_succ,show 2*bs.length+2+1 = 1+(2*bs.length+1)+1 by omega]
    exact .more (by simp [regs]) (pop0 b) ih

private theorem clear1 (y : Bits) :
    Exec (clear 1) (regs x y z) (regs x [] z) (2*y.length+1) := by
  induction y with
  | nil => exact .stop rfl
  | cons b bs ih =>
    rw [List.length_cons,Nat.mul_succ,show 2*bs.length+2+1 = 1+(2*bs.length+1)+1 by omega]
    exact .more (by simp [regs]) (pop1 b) ih

theorem fst :
    ∃ program : Code, ∃ p : Poly, ∀ a b : Bits,
      ∃ t, Run program (pair a b) a t ∧ t ≤ p.atN (pair a b).length := by
  refine ⟨.seq splitPair (.seq (clear 0) (reverse 1 0)),linear 6 7,?_⟩
  intro a b
  have step := Exec.seq (split_run a b) (Exec.seq (clear0 b) (restore _ _ _))
  rw [List.reverse_reverse,List.append_nil,← blank,List.length_reverse] at step
  refine ⟨_,step,?_⟩
  simp only [linear,Poly.atN,pair_length]
  omega

theorem snd :
    ∃ program : Code, ∃ p : Poly, ∀ a b : Bits,
      ∃ t, Run program (pair a b) b t ∧ t ≤ p.atN (pair a b).length := by
  refine ⟨.seq splitPair (clear 1),linear 5 5,?_⟩
  intro a b
  have step := Exec.seq (split_run a b) (clear1 _)
  rw [← blank,List.length_reverse] at step
  refine ⟨_,step,?_⟩
  simp only [linear,Poly.atN,pair_length]
  omega

theorem join :
    ∃ program : Code, ∃ p : Poly, ∀ a b : Bits,
      ∃ t, Run program (pair a b) (a ++ b) t ∧ t ≤ p.atN (pair a b).length := by
  refine ⟨.seq splitPair (reverse 1 0),linear 6 5,?_⟩
  intro a b
  have step := Exec.seq (split_run a b) (restore _ _ _)
  rw [List.reverse_reverse,← blank,List.length_reverse] at step
  refine ⟨_,step,?_⟩
  simp only [linear,Poly.atN,pair_length]
  omega

private def stored (second : Bool) (x y : Bits) :=
  if second then regs x [] y else regs x y []

private def src (second : Bool) := if second then 2 else 1

private theorem get (second : Bool) (x y : Bits) :
    stored second x y (src second) = y := by cases second <;> rfl

private def prepend (i : Nat) (b : Bool) :=
  Code.seq (.pop i) (.seq (.push 0 b) (.push 0 true))

private theorem prepend_run (second b : Bool) (x y : Bits) :
    Exec (prepend (src second) b) (stored second x (b::y))
      (stored second (true::b::x) y) 5 := by
  cases second
  · exact .seq (pop1 b) (.seq (push0 b) (push0 true))
  exact .seq (pop2 b) (.seq (push0 b) (push0 true))

private def step (i : Nat) := Code.branch i (some true) (prepend i true) (prepend i false)
private def send (second : Bool) := Code.loop (src second) none (step (src second))

private theorem send_run (second : Bool) (a b y : Bits) :
    Exec (send second) (stored second (frame a b) y)
      (stored second (frame (y.reverse ++ a) b) []) (7*y.length+1) := by
  induction y generalizing a with
  | nil => exact .stop (by rw [get];rfl)
  | cons q qs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.mul_succ,
      show 7*qs.length+7+1 = 6+(7*qs.length+1)+1 by omega]
    have next := ih (q::a)
    rw [frame] at next
    have one : Exec (step (src second)) (stored second (frame a b) (q::qs))
        (stored second (true::q::frame a b) qs) 6 := by
      cases q
      · exact .no (by simp [get]) (prepend_run second false _ _)
      exact .yes (by simp [get]) (prepend_run second true _ _)
    exact .more (by simp [get]) one next

private def assemble (second : Bool) := Code.seq (.push 0 false) (send second)

private theorem assemble_run (second : Bool) (a b : Bits) :
    Exec (assemble second) (stored second b a.reverse)
      (SingleTime.start (pair a b)) (7*a.length+3) := by
  have begin : Exec (.push 0 false) (stored second b a.reverse)
      (stored second (frame [] b) a.reverse) 1 := by
    cases second <;> exact push0 false
  have endStep := Exec.seq begin (send_run second [] b a.reverse)
  have last : stored second (frame a b) [] = SingleTime.start (pair a b) := by
    rw [blank]; cases second <;> rfl
  rw [List.reverse_reverse,List.append_nil,last,List.length_reverse] at endStep
  rw [show 7*a.length+3 = 1+(7*a.length+1)+1 by omega]
  exact endStep

/-- Split the pair, reverse the raw tail into stack two and reframe
that saved tail in front of the restored first component. -/
def exchange := Code.seq splitPair
  (.seq (reverse 0 2) (.seq (reverse 1 0) (assemble true)))

theorem exchange_run (a b : Bits) :
    Run exchange (pair a b) (pair b a) (12*a.length+12*b.length+11) := by
  have moveRight := save b a.reverse []
  have moveLeft := restore [] a.reverse b.reverse
  rw [List.append_nil] at moveRight
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at moveLeft
  have e := Exec.seq (split_run a b)
    (Exec.seq moveRight (Exec.seq moveLeft (assemble_run true b a)))
  rw [show 12*a.length+12*b.length+11 =
    7*a.length+3+(5*b.length+1+(5*a.length+1+(7*b.length+3)+1)+1)+1 by omega]
  exact e

/-- Reserve stack one for the saved first component while the worker
executes on the second component. Reindexing preserves every step. -/
private def slot : Nat → Nat
  | 0 => 0
  | i+1 => i+2

private def reserve (a : Bits) (m : Stacks) : Stacks
  | 0 => m 0
  | 1 => a
  | i+2 => m (i+1)

private def rename : Code → Code
  | .skip => .skip
  | .push i b => .push (slot i) b
  | .pop i => .pop (slot i)
  | .seq p q => .seq (rename p) (rename q)
  | .branch i t p q => .branch (slot i) t (rename p) (rename q)
  | .loop i t p => .loop (slot i) t (rename p)

private theorem lookup (a : Bits) (m : Stacks) (i : Nat) :
    reserve a m (slot i) = m i := by cases i <;> rfl

private theorem update (a : Bits) (m : Stacks) (i : Nat) (s : Bits) :
    reserve a (put m i s) = put (reserve a m) (slot i) s := by
  funext j
  match j with
  | 0 | 1 | _+2 => cases i <;> simp [reserve,put,slot]

private theorem preserve (a : Bits) {p u v t} (e : Exec p u v t) :
    Exec (rename p) (reserve a u) (reserve a v) t := by
  induction e with
  | skip => exact .skip
  | @push i b m => rw [update,← lookup a m i]; exact .push
  | @pop i m => rw [update,← lookup a m i]; exact .pop
  | seq _ _ h g => exact .seq h g
  | yes eq _ h => exact .yes (by rw [lookup]; exact eq) h
  | no ne _ h => exact .no (by rw [lookup]; exact ne) h
  | stop eq => exact .stop (by rw [lookup]; exact eq)
  | more ne _ _ h g => exact .more (by rw [lookup]; exact ne) h g

private theorem reserved (a b : Bits) : reserve a (SingleTime.start b) = regs b a [] := by
  funext i
  match i with
  | 0 | 1 | 2 | _+3 => rfl

def right (c : Code) := Code.seq splitPair (.seq (rename c) (assemble false))

theorem right_run (a : Bits) {c b d n} (run : Run c b d n) :
    Run (right c) (pair a b) (pair a d) (n+14*a.length+8) := by
  have saved := preserve a.reverse run
  rw [reserved,reserved] at saved
  have step := Exec.seq (split_run a b) (Exec.seq saved (assemble_run false a d))
  rw [show n+14*a.length+8 = 7*a.length+3+(n+(7*a.length+3)+1)+1 by omega]
  exact step

theorem lift (c : Code) :
    ∃ program : Code, ∃ p : Poly, ∀ (a b d : Bits) (n : Nat), Run c b d n →
      ∃ t, Run program (pair a b) (pair a d) t ∧ t ≤ p.atN (a.length + b.length + n) := by
  refine ⟨right c,linear 14 8,?_⟩
  intro a b d n run
  refine ⟨_,right_run a run,?_⟩
  simp only [linear,Poly.atN]
  omega

def left (c : Code) := Code.seq exchange (.seq (right c) exchange)

theorem left_run (b : Bits) {c a d n} (run : Run c a d n) :
    Run (left c) (pair a b) (pair d b) (n+12*a.length+38*b.length+12*d.length+32) := by
  have step := Exec.seq (exchange_run a b) (Exec.seq (right_run b run) (exchange_run b d))
  rw [show n+12*a.length+38*b.length+12*d.length+32 =
    12*a.length+12*b.length+11+(n+14*b.length+8+(12*b.length+12*d.length+11)+1)+1 by omega]
  exact step

theorem liftLeft (c : Code) :
    ∃ program : Code, ∃ p : Poly, ∀ (a b d : Bits) (n : Nat), Run c a d n →
      ∃ t, Run program (pair a b) (pair d b) t ∧ t ≤ p.atN (a.length + b.length + n) := by
  refine ⟨left c,linear 38 32,?_⟩
  intro a b d n run
  refine ⟨_,left_run b run,?_⟩
  have := SelectFlag.output_size run
  simp only [linear,Poly.atN]
  omega

#print axioms dup
#print axioms fst
#print axioms snd
#print axioms join
#print axioms lift
#print axioms liftLeft
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Stack
