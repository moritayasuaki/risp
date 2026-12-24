import HandlerSCTSingleTight
import HandlerSCTSingleOrder

/-!
Transfer the conditional exponential lower bound to returning an
optimal order. The solver returns only a permutation. The price
checker sees both the original input and the returned permutation.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.SingleTime

abbrev PolyOrderEncoding := PolyQuery → List Var → Bits

/-- The input order witnesses the upper cap, so evaluating at an
optimum is sufficient even when the verifier caps the price. -/
theorem PolyQuery.decision (q : PolyQuery) {ys : List Var} (p : ys.Perm q.tests)
    (best : ∀ zs, zs.Perm q.tests → problem.cost [q.root] ys ≤ problem.cost [q.root] zs) :
    q.Yes ↔ Sparse.capped [q.root] ys (count [q.root]) ≤ q.bound := by
  rw [Sparse.capped_eq]
  have le := best q.tests .rfl
  rw [baseline q.live q.sorted] at le
  rw [Nat.min_eq_right le]
  exact ⟨fun ⟨_,perm,h⟩ => Nat.le_trans (best _ perm) h, fun h => ⟨ys,p,h⟩⟩

/-- External implementation hypothesis for deciding the capped
budget on a given permutation of a polynomial-size instance. -/
def PolyPriceChecker (bdd : PolyEncoding) (orders : PolyOrderEncoding) (degree : Nat) : Prop :=
  ∃ (code : Code) (p : Poly), ∀ (q : PolyQuery), q.Compact degree → ∀ ys, ys.Perm q.tests →
    ∃ a t, Run code (frame (bdd q) (orders q ys)) [a] t ∧
      (a = true ↔ Sparse.capped [q.root] ys (count [q.root]) ≤ q.bound) ∧
      t ≤ p.atN (q.tests.length + (bdd q).length)

def FastOrderRate (bdd : PolyEncoding) (orders : PolyOrderEncoding) (degree d : Nat) : Prop :=
  ∃ (code : Code) (p : Poly), ∀ (q : PolyQuery), q.Compact degree → ∃ ys t,
    Run code (bdd q) (orders q ys) t ∧ ys.Perm q.tests ∧
      (∀ zs, zs.Perm q.tests → problem.cost [q.root] ys ≤ problem.cost [q.root] zs) ∧
      t ≤ p.atN (q.tests.length + (bdd q).length) * 2^((d-1) * q.tests.length / d)

/-- Copy the query, run the optimizer and price its answer. The finite
program pays explicitly for the input copy and its framing. -/
theorem decide_rate {bdd : PolyEncoding} {orders : PolyOrderEncoding} {degree d : Nat}
    (checker : PolyPriceChecker bdd orders degree)
    (algorithm : FastOrderRate bdd orders degree d) : FastRate bdd degree d := by
  obtain ⟨test,c,check⟩ := checker
  obtain ⟨solver,p,solve⟩ := algorithm
  let rest : Poly := .add (.add (.mul (.num 19) .arg) c) (.num 9)
  refine ⟨.seq (paired solver) test,.add p rest,?_⟩
  intro q compact
  obtain ⟨ys,s,run,perm,best,work⟩ := solve q compact
  obtain ⟨a,t,price,ok,bound⟩ := check q compact ys perm
  refine ⟨a,_,Exec.seq (paired_run run) price,ok.trans (q.decision perm best).symm,?_⟩
  let n := q.tests.length + (bdd q).length
  let calls := 2^((d-1) * q.tests.length / d)
  have len : (bdd q).length ≤ n := Nat.le_add_left _ _
  have positive : 0 < calls := Nat.pow_pos (by decide)
  change s + 19*(bdd q).length + 8 + t + 1 ≤ (p.atN n + (19*n + c.atN n + 9)) * calls
  rw [Nat.add_mul]
  have h := Nat.le_mul_of_pos_right (19*n + c.atN n + 9) positive
  change t ≤ c.atN n at bound
  change s ≤ p.atN n * calls at work
  omega

/-- With a parameter-tight reduction and a polynomial price checker,
SETH rules out a uniform improvement of the exponential rate across
all polynomial degrees, even for returning an optimal order alone. -/
theorem no_faster_order (sat : SATEncoding) (bdd : PolyEncoding) (orders : PolyOrderEncoding)
    (hard : SETH sat) (tight : Tight sat bdd) (checker : ∀ degree, PolyPriceChecker bdd orders degree)
    (d : Nat) (hd : d ≥ 2) : ∃ degree, ¬ FastOrderRate bdd orders degree d := by
  obtain ⟨degree,slow⟩ := no_faster_base sat bdd hard tight d hd
  exact ⟨degree,fun fast => slow (decide_rate (checker degree) fast)⟩

#print axioms PolyQuery.decision
#print axioms decide_rate
#print axioms no_faster_order
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.SingleTime
