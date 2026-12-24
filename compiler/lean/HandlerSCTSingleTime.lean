import HandlerSCTSingleTarget
import HandlerSCTSingleSAT

/-!
Time transfer for single-root decision. A program is a finite piece of
syntax over bit stacks. Execution counts local instructions. The SAT
algorithm may also use a batch of independent calls with a linear scan to
decode their inputs and take the disjunction of their one-bit answers.
All machines and encodings are fixed independently of the input.

The sparsification lemma and efficient realization of the reduction are
external hypotheses. This file proves the composition and its exponent.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.SingleTime
open SingleTarget

abbrev Bits := List Bool
abbrev Stacks := Nat → Bits

/-- Only finitely many stack indices occur in a program. Each primitive
reads or changes just the top of one bit stack. A loop stops when
the top equals the specified marker, with none for the empty stack. -/
inductive Code
  | skip
  | push (i : Nat) (bit : Bool)
  | pop (i : Nat)
  | seq (p q : Code)
  | branch (i : Nat) (test : Option Bool) (p q : Code)
  | loop (i : Nat) (test : Option Bool) (p : Code)

def put (m : Stacks) (i : Nat) (xs : Bits) : Stacks :=
  fun j => if i = j then xs else m j

def start (xs : Bits) : Stacks := put (fun _ => []) 0 xs

inductive Exec : Code → Stacks → Stacks → Nat → Prop
  | skip : Exec .skip m m 1
  | push : Exec (.push i b) m (put m i (b :: m i)) 1
  | pop : Exec (.pop i) m (put m i (m i).tail) 1
  | seq : Exec p x y a → Exec q y z b → Exec (.seq p q) x z (a+b+1)
  | yes : (x i).head? = t → Exec p x y a → Exec (.branch i t p q) x y (a+1)
  | no : (x i).head? ≠ t → Exec q x y a → Exec (.branch i t p q) x y (a+1)
  | stop : (x i).head? = t → Exec (.loop i t p) x x 1
  | more : (x i).head? ≠ t → Exec p x y a → Exec (.loop i t p) y z b →
      Exec (.loop i t p) x z (a+b+1)

theorem Exec.unique {p x y z a b} (r : Exec p x y a) (s : Exec p x z b) :
    y = z ∧ a = b := by
  induction r generalizing z b <;> cases s <;> grind

/-- The subroutine convention leaves a clean workspace and its result on stack zero. -/
def Run (p : Code) (x y : Bits) (a : Nat) := Exec p (start x) (start y) a

theorem Run.unique {p x y z a b} (r : Run p x y a) (s : Run p x z b) :
    y = z ∧ a = b := by
  obtain ⟨e,t⟩ := Exec.unique r s
  exact ⟨congrFun e 0,t⟩

/-- Prefix code with a true marker before each data bit and a false
terminator. An empty list of strings requires no markers. -/
def frame : Bits → Bits → Bits
  | [], rest => false :: rest
  | b::bs, rest => true :: b :: frame bs rest

def pack : List Bits → Bits
  | [] => []
  | x::xs => frame x (pack xs)

private theorem frame_inj {a b rest tail} (e : frame a rest = frame b tail) :
    a = b ∧ rest = tail := by
  induction a generalizing b with
  | nil => cases b <;> simp [frame] at *; exact e
  | cons x xs ih =>
    cases b with
    | nil => simp [frame] at e
    | cons y ys =>
      simp only [frame,List.cons.injEq] at e
      obtain ⟨rfl,rfl⟩ := ih e.2.2
      simp [e.2.1]

private theorem nonempty (a rest) : frame a rest ≠ [] := by cases a <;> simp [frame]

theorem pack_inj {xs ys} (h : pack xs = pack ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => cases ys with
    | nil => rfl
    | cons y ys => exact (nonempty y (pack ys) h.symm).elim
  | cons x xs ih =>
    cases ys with
    | nil => exact (nonempty x (pack xs) h).elim
    | cons y ys =>
      obtain ⟨rfl,e⟩ := frame_inj h
      exact congrArg (List.cons x) (ih e)

/-- Independent subroutine runs over a prefix-coded string list. -/
inductive Batch (p : Code) : List Bits → Bool → Nat → Prop
  | nil : Batch p [] false 0
  | cons : Run p x [b] a → Batch p xs c d → Batch p (x::xs) (b || c) (a+d)

theorem Batch.unique {p xs b c u v} (r : Batch p xs b u) (s : Batch p xs c v) :
    b = c ∧ u = v := by
  induction r generalizing c v with
  | nil => cases s; exact ⟨rfl,rfl⟩
  | cons first rest ih =>
    cases s with
    | cons a b =>
      obtain ⟨e,rfl⟩ := first.unique a
      obtain ⟨rfl,rfl⟩ := ih b
      simp [List.cons.inj e |>.1]

/-- A producer followed by a worker and a final OR. The encoding length
pays for reading the producer output and dispatching each call. -/
def Decide (producer worker : Code) (input : Bits) (result : Bool) (time : Nat) : Prop :=
  ∃ tasks a b, Run producer input (pack tasks) a ∧ Batch worker tasks result b ∧
    time = a + (pack tasks).length + b + 1

theorem Decide.unique {p w input b c u v} (r : Decide p w input b u) (s : Decide p w input c v) :
    b = c ∧ u = v := by
  obtain ⟨xs,a,d,x,y,rfl⟩ := r
  obtain ⟨ys,f,g,z,t,rfl⟩ := s
  obtain ⟨e,rfl⟩ := x.unique z
  obtain rfl := pack_inj e
  obtain ⟨rfl,rfl⟩ := y.unique t
  exact ⟨rfl,rfl⟩

/-- Nonnegative polynomial overhead, with syntactic closure under composition. -/
inductive Poly
  | num (c : Nat)
  | arg
  | add (a b : Poly)
  | mul (a b : Poly)
  | comp (a b : Poly)

def Poly.atN : Poly → Nat → Nat
  | .num c, _ => c
  | .arg, n => n
  | .add p q, n => p.atN n + q.atN n
  | .mul p q, n => p.atN n * q.atN n
  | .comp p q, n => p.atN (q.atN n)

theorem Poly.mono (p : Poly) {n m : Nat} (h : n ≤ m) : p.atN n ≤ p.atN m := by
  induction p generalizing n m with
  | num => exact Nat.le_refl _
  | arg => exact h
  | add _ _ a b => exact Nat.add_le_add (a h) (b h)
  | mul _ _ a b => exact Nat.mul_le_mul (a h) (b h)
  | comp _ _ a b => exact a (b h)

open SingleSAT

abbrev SATEncoding := CNF → Bits
abbrev QueryEncoding := Query → Bits

/-- The variable count for a densely numbered, zero-based formula. -/
def arity (f : CNF) := f.flatten.foldl (fun n l => max n (l.1+1)) 0

def input (sat : SATEncoding) (f : CNF) := arity f + (sat f).length
def sizeOfQuery (bdd : QueryEncoding) (q : Query) := q.tests.length + (bdd q).length

def FastSAT (sat : SATEncoding) (k d : Nat) : Prop :=
  ∃ (producer worker : Code) (p : Poly), ∀ f, Width f k →
    ∃ b t, Decide producer worker (sat f) b t ∧ (b = true ↔ Sat f) ∧
      t ≤ p.atN (input sat f) * 2^((d-1) * arity f / d)

/-- A cofinal sequence of exponential rates approaching base two.
The argument below only needs d = 2. -/
def SETH (sat : SATEncoding) : Prop :=
  ∀ d ≥ 2, ∃ k, ¬ FastSAT sat k d

/-- The specific consequence of sparsification used here. The batch
generator emits formulas of width k and linearly many clauses. Scanning
the output and counting the queries are included in the time budget. -/
def Sparsify (sat : SATEncoding) : Prop :=
  ∀ k, ∃ (gen : Code) (b : Nat) (p : Poly), ∀ f, Width f k →
    ∃ fs : List CNF, ∃ t,
      Run gen (sat f) (pack (fs.map sat)) t ∧
      (Sat f ↔ ∃ g ∈ fs, Sat g) ∧
      (∀ g ∈ fs, Width g k ∧ g.length ≤ b * (arity f + 1) ∧
        input sat g ≤ p.atN (input sat f)) ∧
      t + (pack (fs.map sat)).length + fs.length ≤ p.atN (input sat f) * 2^(arity f/4)

/-- Efficient realization of a given mathematical reduction. Charge
both its running time and the size of the actual encoded DAG query. -/
def Polynomial (sat : SATEncoding) (bdd : QueryEncoding) (reduce : CNF → Query) : Prop :=
  ∀ k, ∃ (code : Code) (p : Poly), ∀ f, Width f k →
    ∃ t, Run code (sat f) (bdd (reduce f)) t ∧
      t + sizeOfQuery bdd (reduce f) ≤ p.atN (input sat f)

def Fast (bdd : QueryEncoding) (r : Nat) : Prop :=
  ∃ (code : Code) (p : Poly), ∀ q, ∃ b t,
    Run code (bdd q) [b] t ∧ (b = true ↔ Yes q) ∧
      t ≤ p.atN (sizeOfQuery bdd q) * 2^(q.tests.length / r)

/-- Even a separate finite machine for every fixed positive rate is allowed. -/
def Subexponential (bdd : QueryEncoding) : Prop := ∀ r ≥ 1, Fast bdd r

private theorem batch_bound (worker : Code) (sat : SATEncoding) (fs : List CNF) (limit : Nat)
    (run : ∀ g ∈ fs, ∃ a t, Run worker (sat g) [a] t ∧ (a = true ↔ Sat g) ∧ t ≤ limit) :
    ∃ b t, Batch worker (fs.map sat) b t ∧ (b = true ↔ ∃ g ∈ fs, Sat g) ∧
      t ≤ fs.length * limit := by
  induction fs with
  | nil => exact ⟨false,0,.nil,by simp,by simp⟩
  | cons f fs ih =>
    obtain ⟨a,s,x,hf,u⟩ := run f List.mem_cons_self
    obtain ⟨b,t,y,hg,v⟩ := ih (fun g m => run g (List.mem_cons_of_mem f m))
    refine ⟨a || b,s+t,.cons x y,?_,?_⟩
    · simp [hf,hg]
    · rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
      exact Nat.add_le_add v u

def factor (k b : Nat) := 960 * ((k+1)*b) + 16129

theorem quarter {k b n m l : Nat}
    (clauses : l ≤ b * (n+1)) (tests : m ≤ 960 * ((k+1)*l) + 16129) :
    m / (4 * factor k b) ≤ (n+1)/4 := by
  have big : m ≤ (n+1) * factor k b := by
    calc
      _ ≤ 960 * ((k+1)*l) + 16129 := tests
      _ ≤ 960 * ((k+1)*(b*(n+1))) + 16129*(n+1) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ clauses))
          (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
      _ = (n+1) * factor k b := by unfold factor; rw [Nat.mul_add (n+1)]; ac_rfl
  have pos : 0 < factor k b := by unfold factor; omega
  apply (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr
  apply Nat.le_of_mul_le_mul_right _ pos
  rw [Nat.mul_assoc]
  exact Nat.le_trans (Nat.div_mul_le_self m _) big

private theorem total {n startTime scan queries batchTime p w : Nat}
    (first : startTime + scan + queries ≤ p * 2^(n/4))
    (calls : batchTime ≤ queries * (w * 2^((n+1)/4))) :
    startTime + scan + batchTime + 1 ≤ (p * (w+1) + 1) * 2^(n/2) := by
  let l := w * 2^((n+1)/4)
  calc
    _ ≤ (startTime + scan + queries) * (l+1) + 1 := by
      have upper := Nat.mul_le_mul_right l (Nat.le_add_left queries (startTime+scan))
      change batchTime ≤ queries * l at calls
      rw [Nat.mul_succ]
      omega
    _ ≤ p * 2^(n/4) * ((w+1)*2^((n+1)/4)) + 1 := by
      apply Nat.add_le_add_right
      apply Nat.mul_le_mul first
      rw [Nat.succ_mul]
      exact Nat.add_le_add_left (Nat.pow_pos (by decide)) _
    _ = p * (w+1) * 2^(n/4+(n+1)/4) + 1 := by rw [Nat.pow_add]; ac_rfl
    _ ≤ (p * (w+1) + 1) * 2^(n/2) := by
      rw [Nat.succ_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (by omega)))
        (Nat.pow_pos (by decide))

/-- Explicit loss in the exponent for a sparsification density b and
width k. The generator, reducer and solver are fixed across all inputs. -/
theorem transfer (sat : SATEncoding) (bdd : QueryEncoding) (ipz : Sparsify sat)
    (reduce : CNF → Query) (sound : ∀ f, Yes (reduce f) ↔ Sat f)
    (size : ∀ {f : CNF} {k : Nat}, Width f k →
      (reduce f).tests.length ≤ 960 * ((k+1)*f.length) + 16129)
    (efficient : Polynomial sat bdd reduce) (k : Nat) :
    ∃ b, Fast bdd (4 * factor k b) → FastSAT sat k 2 := by
  obtain ⟨gen,b,p,split⟩ := ipz k
  refine ⟨b,?_⟩
  intro fast
  obtain ⟨solver,w,solve⟩ := fast
  obtain ⟨red,c,generate⟩ := efficient k
  let r := c.comp p
  let cost := (r.add (w.comp r)).add (.num 1)
  refine ⟨gen,.seq red solver,(p.mul (cost.add (.num 1))).add (.num 1),?_⟩
  intro f fw
  obtain ⟨fs,s,start,iffSat,sparse,budget⟩ := split f fw
  let n := arity f
  let x := input sat f
  let limit := cost.atN x * 2^((n+1)/4)
  have run : ∀ g ∈ fs, ∃ a t, Run (.seq red solver) (sat g) [a] t ∧
      (a = true ↔ Sat g) ∧ t ≤ limit := by
    intro g hg
    obtain ⟨gw,linear,small⟩ := sparse g hg
    obtain ⟨t,encoded,price⟩ := generate g gw
    obtain ⟨a,u,answer,ok,work⟩ := solve (reduce g)
    refine ⟨a,t+u+1,Exec.seq encoded answer,ok.trans (sound g),?_⟩
    have cap : t + sizeOfQuery bdd (reduce g) ≤ r.atN x := Nat.le_trans price (c.mono small)
    have e : (reduce g).tests.length / (4 * factor k b) ≤ (n+1)/4 :=
      quarter linear (size gw)
    have positive : 0 < 2^((n+1)/4) := Nat.pow_pos (by decide)
    change t + u + 1 ≤ (r.atN x + w.atN (r.atN x) + 1) * 2^((n+1)/4)
    rw [Nat.add_mul,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (Nat.add_le_add
      (Nat.le_trans (show t ≤ r.atN x by omega) (Nat.le_mul_of_pos_right _ positive))
      (Nat.le_trans work (Nat.mul_le_mul (w.mono (by omega))
        (Nat.pow_le_pow_right (by decide) e)))) positive
  obtain ⟨a,t,batch,ok,calls⟩ := batch_bound _ _ fs limit run
  refine ⟨a,s+(pack (fs.map sat)).length+t+1,⟨fs.map sat,s,t,start,batch,rfl⟩,
    ok.trans iffSat.symm,?_⟩
  simp only [show 2-1 = 1 by decide,Nat.one_mul]
  exact total budget calls

/-- Some fixed positive exponent is impossible even on one root
with at most fourteen nonterminal nodes per essential test. -/
theorem hard_rate (sat : SATEncoding) (bdd : QueryEncoding) (hard : SETH sat)
    (ipz : Sparsify sat) (reduce : CNF → Query) (sound : ∀ f, Yes (reduce f) ↔ Sat f)
    (size : ∀ {f : CNF} {k : Nat}, Width f k →
      (reduce f).tests.length ≤ 960 * ((k+1)*f.length) + 16129)
    (efficient : Polynomial sat bdd reduce) : ∃ r ≥ 1, ¬ Fast bdd r := by
  obtain ⟨k,h⟩ := hard 2 (by decide)
  obtain ⟨b,faster⟩ := transfer sat bdd ipz reduce sound size efficient k
  exact ⟨4 * factor k b,by unfold factor; omega,fun fast => h (faster fast)⟩

theorem no_subexponential (sat : SATEncoding) (bdd : QueryEncoding) (hard : SETH sat)
    (ipz : Sparsify sat) (reduce : CNF → Query) (sound : ∀ f, Yes (reduce f) ↔ Sat f)
    (size : ∀ {f : CNF} {k : Nat}, Width f k →
      (reduce f).tests.length ≤ 960 * ((k+1)*f.length) + 16129)
    (efficient : Polynomial sat bdd reduce) : ¬ Subexponential bdd := by
  obtain ⟨r,pos,impossible⟩ := hard_rate sat bdd hard ipz reduce sound size efficient
  exact fun fast => impossible (fast r pos)

#print axioms Exec.unique
#print axioms Decide.unique
#print axioms transfer
#print axioms hard_rate
#print axioms no_subexponential
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.SingleTime
