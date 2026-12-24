import HandlerSCTSingleTime

/-!
Conditional base-two transfer for a parameter-preserving reduction.
The reduction is an explicit hypothesis. The sparse linear reduction
in HandlerSCTSingleTime does not supply this sharper bound on tests.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.SingleTime
open SingleSAT

/-- A single live reduced root. The degree of the node bound is
specified separately, so it can depend on the SAT clause width. -/
structure PolyQuery where
  root : BDD
  tests : List Var
  bound : Nat
  live : Live [root] tests
  sorted : tests.Pairwise Before
  cap : bound ≤ count [root]

def PolyQuery.Yes (q : PolyQuery) : Prop :=
  ∃ ys, ys.Perm q.tests ∧ problem.cost [q.root] ys ≤ q.bound

def PolyQuery.Compact (q : PolyQuery) (degree : Nat) : Prop :=
  count [q.root] ≤ (q.tests.length + 2)^degree

abbrev PolyEncoding := PolyQuery → Bits

/-- A bounded-width SAT instance with N variables must produce a
single correct query on at most N + c log₂(N+2) tests. The machine,
polynomial, degree and c are fixed at each width. The budget includes
the framed output and the test count. -/
def Tight (sat : SATEncoding) (bdd : PolyEncoding) : Prop :=
  ∀ k, ∃ (degree c : Nat) (producer : Code) (p : Poly), ∀ f, Width f k →
    ∃ (q : PolyQuery) (t : Nat),
      Run producer (sat f) (pack [bdd q]) t ∧
      (q.Yes ↔ Sat f) ∧ q.Compact degree ∧
      q.tests.length ≤ arity f + c * (arity f + 2).log2 ∧
      t + (pack [bdd q]).length + (q.tests.length + (bdd q).length) ≤ p.atN (input sat f)

/-- Exponential rate 1−1/d, allowing an arbitrary polynomial factor.
Each fixed degree may have its own solver and polynomial. -/
def FastRate (bdd : PolyEncoding) (degree d : Nat) : Prop :=
  ∃ (code : Code) (w : Poly), ∀ q : PolyQuery, q.Compact degree →
    ∃ b t, Run code (bdd q) [b] t ∧ (b = true ↔ q.Yes) ∧
      t ≤ w.atN (q.tests.length + (bdd q).length) * 2^((d-1) * q.tests.length / d)

/-- Adding logarithmically many tests changes only the polynomial
factor, even with both exponential rates rounded down. -/
theorem tight_rate {n m c d : Nat} (hd : d ≥ 2)
    (hm : m ≤ n + c * (n+2).log2) :
    2^((d-1) * m / d) ≤ (n+2)^c * 2^((d-1) * n / d) := by
  have e : (d-1) * m / d ≤ c * (n+2).log2 + (d-1) * n / d := by
    rw [← Nat.mul_add_div (by omega : 0 < d)]
    apply Nat.div_le_div_right
    apply Nat.le_trans (Nat.mul_le_mul_left _ hm)
    rw [Nat.mul_add,Nat.add_comm]
    exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) _
  apply Nat.le_trans (Nat.pow_le_pow_right (by decide) e)
  rw [Nat.pow_add,Nat.mul_comm c,Nat.pow_mul]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.log2_self_le (by omega)) c)

private def overhead : Nat → Poly
  | 0 => .num 1
  | c+1 => .mul (overhead c) (.add .arg (.num 2))

private theorem overhead_eq (c n : Nat) : (overhead c).atN n = (n+2)^c := by
  induction c with
  | zero => rfl
  | succ c ih => simp only [overhead,Poly.atN,ih,Nat.pow_succ]

/-- The same denominator d transfers to SAT. Only the degree and the
polynomial overhead can depend on k. -/
theorem tight_transfer (sat : SATEncoding) (bdd : PolyEncoding)
    (tight : Tight sat bdd) (k d : Nat) (hd : d ≥ 2) :
    ∃ degree, FastRate bdd degree d → FastSAT sat k d := by
  obtain ⟨degree,c,gen,p,make⟩ := tight k
  refine ⟨degree,?_⟩
  intro fast
  obtain ⟨worker,w,solve⟩ := fast
  refine ⟨gen,worker,(p.add ((w.comp p).mul (overhead c))).add (.num 1),?_⟩
  intro f width
  obtain ⟨q,t,run,correct,compact,tests,budget⟩ := make f width
  obtain ⟨b,u,call,ok,cost⟩ := solve q compact
  have batch : Batch worker [bdd q] b u := by
    simpa using Batch.cons call Batch.nil
  refine ⟨b,t+(pack [bdd q]).length+u+1,⟨[bdd q],t,u,run,batch,rfl⟩,ok.trans correct,?_⟩
  let x := input sat f
  let e := 2^((d-1) * arity f / d)
  have positive : 0 < e := Nat.pow_pos (by decide)
  have nle : arity f ≤ x := Nat.le_add_right ..
  have rate : 2^((d-1) * q.tests.length / d) ≤ (overhead c).atN x * e := by
    rw [overhead_eq]
    exact Nat.le_trans (tight_rate hd tests)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_right nle _) _))
  have small : q.tests.length + (bdd q).length ≤ p.atN x :=
    Nat.le_trans (Nat.le_add_left ..) budget
  have first : t + (pack [bdd q]).length ≤ p.atN x :=
    Nat.le_trans (Nat.le_add_right ..) budget
  change _ ≤ (p.atN x + w.atN (p.atN x) * (overhead c).atN x + 1) * e
  rw [Nat.add_mul,Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  exact Nat.add_le_add
    (Nat.add_le_add (Nat.le_trans first (Nat.le_mul_of_pos_right _ positive))
      (Nat.le_trans cost (Nat.mul_le_mul (w.mono small) rate))) positive

/-- Given the logarithmic-overhead reduction, SETH excludes every
fixed improvement of the exponential rate that works across all
polynomial node bounds. This leaves rate one itself untouched. -/
theorem no_faster_base (sat : SATEncoding) (bdd : PolyEncoding) (hard : SETH sat)
    (tight : Tight sat bdd) (d : Nat) (hd : d ≥ 2) :
    ∃ degree, ¬ FastRate bdd degree d := by
  obtain ⟨k,slow⟩ := hard d hd
  obtain ⟨degree,transferSAT⟩ := tight_transfer sat bdd tight k d hd
  exact ⟨degree,fun fast => slow (transferSAT fast)⟩

#print axioms tight_rate
#print axioms tight_transfer
#print axioms no_faster_base
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.SingleTime
