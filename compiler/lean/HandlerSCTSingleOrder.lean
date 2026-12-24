import HandlerSCTSingleTime

/-!
A returned optimal order also answers the budget question. Preserve the
original input during optimization, prepend it to the returned permutation
and use a polynomial-time price checker. The stack program below pays for
copying and framing, including when the original input is empty.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.SingleTime
open SingleTarget SingleSAT

/-- Leave stacks 1 and 2 for input preservation, keeping the result on stack zero. -/
private def slot : Nat → Nat
  | 0 => 0
  | i+1 => i+3

private def reserve (xs : Bits) (m : Stacks) : Stacks
  | 0 => m 0
  | 1 => []
  | 2 => xs
  | i+3 => m (i+1)

private def reindex : Code → Code
  | .skip => .skip
  | .push i b => .push (slot i) b
  | .pop i => .pop (slot i)
  | .seq p q => .seq (reindex p) (reindex q)
  | .branch i t p q => .branch (slot i) t (reindex p) (reindex q)
  | .loop i t p => .loop (slot i) t (reindex p)

private theorem lookup (xs : Bits) (m : Stacks) (i : Nat) :
    reserve xs m (slot i) = m i := by cases i <;> rfl

private theorem update (xs : Bits) (m : Stacks) (i : Nat) (ys : Bits) :
    reserve xs (put m i ys) = put (reserve xs m) (slot i) ys := by
  funext j
  match j with
  | 0 | 1 | 2 | _+3 => cases i <;> simp [reserve,put,slot]

private theorem keep (xs : Bits) {p x y t} (run : Exec p x y t) :
    Exec (reindex p) (reserve xs x) (reserve xs y) t := by
  induction run with
  | skip => exact .skip
  | @push i b m => rw [update,← lookup xs m i]; exact .push
  | @pop i m => rw [update,← lookup xs m i]; exact .pop
  | seq _ _ a b => exact .seq a b
  | yes h _ a => exact .yes (by rw [lookup]; exact h) a
  | no h _ a => exact .no (by rw [lookup]; exact h) a
  | stop h => exact .stop (by rw [lookup]; exact h)
  | more h _ _ a b => exact .more (by rw [lookup]; exact h) a b

private def regs (x y z : Bits) : Stacks
  | 0 => x
  | 1 => y
  | 2 => z
  | _+3 => []

private theorem blank (x : Bits) : start x = regs x [] [] := by
  funext j
  match j with
  | 0 | 1 | 2 | _+3 => rfl

private theorem saved (z x : Bits) : reserve z (start x) = regs x [] z := by
  funext j
  match j with
  | 0 | 1 | 2 | _+3 => rfl

private theorem put0 (x y z a : Bits) : put (regs x y z) 0 a = regs a y z := by
  funext j
  match j with
  | 0 | 1 | 2 | _+3 => rfl

private theorem put1 (x y z a : Bits) : put (regs x y z) 1 a = regs x a z := by
  funext j
  match j with
  | 0 | 1 | 2 | _+3 => rfl

private theorem put2 (x y z a : Bits) : put (regs x y z) 2 a = regs x y a := by
  funext j
  match j with
  | 0 | 1 | 2 | _+3 => rfl

private def forkBit (b : Bool) : Code := .seq (.seq (.push 1 b) (.push 2 b)) (.pop 0)
private def backBit (b : Bool) : Code := .seq (.push 0 b) (.pop 1)
private def packBit (b : Bool) : Code := .seq (.seq (.push 0 b) (.push 0 true)) (.pop 2)
private def readBit (i : Nat) (op : Bool → Code) : Code :=
  .branch i (some true) (op true) (op false)

private theorem fork_one (b : Bool) (x y z : Bits) :
    Exec (readBit 0 forkBit) (regs (b::x) y z) (regs x (b::y) (b::z)) 6 := by
  have step : Exec (forkBit b) (regs (b::x) y z) (regs x (b::y) (b::z)) 5 := by
    have a := Exec.push (m := regs (b::x) y z) (i := 1) (b := b)
    have c := Exec.push (m := regs (b::x) (b::y) z) (i := 2) (b := b)
    have d := Exec.pop (m := regs (b::x) (b::y) (b::z)) (i := 0)
    rw [put1] at a
    rw [put2] at c
    rw [put0] at d
    exact .seq (.seq a c) d
  cases b
  · exact .no (by simp [regs]) step
  · exact .yes rfl step

private theorem back_one (b : Bool) (x y z : Bits) :
    Exec (readBit 1 backBit) (regs x (b::y) z) (regs (b::x) y z) 4 := by
  have step : Exec (backBit b) (regs x (b::y) z) (regs (b::x) y z) 3 := by
    have a := Exec.push (m := regs x (b::y) z) (i := 0) (b := b)
    have c := Exec.pop (m := regs (b::x) (b::y) z) (i := 1)
    rw [put0] at a
    rw [put1] at c
    exact .seq a c
  cases b
  · exact .no (by simp [regs]) step
  · exact .yes rfl step

private theorem pack_one (b : Bool) (x z : Bits) :
    Exec (readBit 2 packBit) (regs x [] (b::z)) (regs (true::b::x) [] z) 6 := by
  have step : Exec (packBit b) (regs x [] (b::z)) (regs (true::b::x) [] z) 5 := by
    have a := Exec.push (m := regs x [] (b::z)) (i := 0) (b := b)
    have c := Exec.push (m := regs (b::x) [] (b::z)) (i := 0) (b := true)
    have d := Exec.pop (m := regs (true::b::x) [] (b::z)) (i := 2)
    rw [put0] at a c
    rw [put2] at d
    exact .seq (.seq a c) d
  cases b
  · exact .no (by simp [regs]) step
  · exact .yes rfl step

private def forkAll : Code := .loop 0 none (readBit 0 forkBit)
private def backAll : Code := .loop 1 none (readBit 1 backBit)
private def packAll : Code := .loop 2 none (readBit 2 packBit)

private theorem fork_all (x y z : Bits) :
    Exec forkAll (regs x y z) (regs [] (x.reverse ++ y) (x.reverse ++ z)) (7*x.length+1) := by
  induction x generalizing y z with
  | nil => exact .stop rfl
  | cons b xs ih =>
    have run := Exec.more (i := 0) (t := none) (by simp [regs])
      (fork_one b xs y z) (ih (b::y) (b::z))
    simpa only [forkAll,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.mul_succ,Nat.add_comm 6 (7*xs.length+1),Nat.add_assoc] using run

private theorem back_all (x y z : Bits) :
    Exec backAll (regs x y z) (regs (y.reverse ++ x) [] z) (5*y.length+1) := by
  induction y generalizing x with
  | nil => exact .stop rfl
  | cons b ys ih =>
    have run := Exec.more (i := 1) (t := none) (by simp [regs])
      (back_one b x ys z) (ih (b::x))
    simpa only [backAll,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.mul_succ,Nat.add_comm 4 (5*ys.length+1),Nat.add_assoc] using run

private theorem pack_all (x y z : Bits) :
    Exec packAll (regs (frame x y) [] z) (regs (frame (z.reverse ++ x) y) [] [])
      (7*z.length+1) := by
  induction z generalizing x with
  | nil => exact .stop rfl
  | cons b zs ih =>
    have run := Exec.more (i := 2) (t := none) (by simp [regs])
      (pack_one b (frame x y) zs) (ih (b::x))
    simpa only [packAll,List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      Nat.mul_succ,Nat.add_comm 6 (7*zs.length+1),Nat.add_assoc] using run

def paired (p : Code) : Code :=
  .seq (.seq forkAll backAll) (.seq (reindex p) (.seq (.push 0 false) packAll))

theorem paired_run {p x y t} (run : Run p x y t) :
    Run (paired p) x (frame x y) (t + 19*x.length + 8) := by
  have a := fork_all x [] []
  have b := back_all [] x.reverse x.reverse
  have c := keep x.reverse run
  have d := Exec.push (i := 0) (b := false) (m := regs y [] x.reverse)
  have e := pack_all [] y x.reverse
  rw [put0] at d
  rw [saved,saved] at c
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at a b e
  rw [Run,blank,blank,paired]
  have work := Exec.seq (Exec.seq a b) (Exec.seq c (Exec.seq d e))
  rw [show t + 19*x.length + 8 = 7*x.length + 1 + (5*x.length+1) + 1 +
      (t + (1 + (7*x.length+1) + 1) + 1) + 1 by omega]
  exact work

abbrev OrderEncoding := Query → List Var → Bits

/-- External implementation hypothesis for the capped price calculation
on any genuine permutation. The implementation receives the original
input and the encoded permutation, with a self-delimiting first field. -/
def PriceChecker (bdd : QueryEncoding) (orders : OrderEncoding) : Prop :=
  ∃ (code : Code) (p : Poly), ∀ q ys, ys.Perm q.tests →
    ∃ a t, Run code (frame (bdd q) (orders q ys)) [a] t ∧
      (a = true ↔ Sparse.capped [q.root] ys (count [q.root]) ≤ q.bound) ∧
      t ≤ p.atN (sizeOfQuery bdd q)

def FastOrder (bdd : QueryEncoding) (orders : OrderEncoding) (r : Nat) : Prop :=
  ∃ (code : Code) (p : Poly), ∀ q, ∃ ys t,
    Run code (bdd q) (orders q ys) t ∧ ys.Perm q.tests ∧
      (∀ zs, zs.Perm q.tests → problem.cost [q.root] ys ≤ problem.cost [q.root] zs) ∧
      t ≤ p.atN (sizeOfQuery bdd q) * 2^(q.tests.length / r)

def SubexponentialOrder (bdd : QueryEncoding) (orders : OrderEncoding) : Prop :=
  ∀ r ≥ 1, FastOrder bdd orders r

/-- Return an order, then use its exact price to decide the budget.
This consumes no exponential factor beyond the one assumed for ordering. -/
theorem decide_order {bdd : QueryEncoding} {orders : OrderEncoding} {r : Nat}
    (checker : PriceChecker bdd orders) (algorithm : FastOrder bdd orders r) : Fast bdd r := by
  obtain ⟨test,c,check⟩ := checker
  obtain ⟨solver,p,solve⟩ := algorithm
  let rest : Poly := .add (.add (.mul (.num 19) .arg) c) (.num 9)
  refine ⟨.seq (paired solver) test,.add p rest,?_⟩
  intro q
  obtain ⟨ys,s,run,perm,best,work⟩ := solve q
  obtain ⟨a,t,price,ok,bound⟩ := check q ys perm
  refine ⟨a,_,Exec.seq (paired_run run) price,ok.trans (decide_by_order q perm best).symm,?_⟩
  let n := sizeOfQuery bdd q
  let calls := 2^(q.tests.length / r)
  have len : (bdd q).length ≤ n := Nat.le_add_left _ _
  have positive : 0 < calls := Nat.pow_pos (by decide)
  change s + 19*(bdd q).length + 8 + t + 1 ≤ (p.atN n + (19*n + c.atN n + 9)) * calls
  rw [Nat.add_mul]
  have h := Nat.le_mul_of_pos_right (19*n + c.atN n + 9) positive
  change t ≤ c.atN n at bound
  change s ≤ p.atN n * calls at work
  omega

theorem no_subexponential_order (sat : SATEncoding) (bdd : QueryEncoding)
    (orders : OrderEncoding) (hard : SETH sat) (ipz : Sparsify sat) (reduce : CNF → Query)
    (sound : ∀ f, Yes (reduce f) ↔ Sat f)
    (size : ∀ {f : CNF} {k : Nat}, Width f k →
      (reduce f).tests.length ≤ 960 * ((k+1)*f.length) + 16129)
    (efficient : Polynomial sat bdd reduce) (checker : PriceChecker bdd orders) :
    ¬ SubexponentialOrder bdd orders := by
  intro fast
  exact no_subexponential sat bdd hard ipz reduce sound size efficient
    (fun r pos => decide_order checker (fast r pos))

#print axioms paired_run
#print axioms decide_order
#print axioms no_subexponential_order
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.SingleTime
