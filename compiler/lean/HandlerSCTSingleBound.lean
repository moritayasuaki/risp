import HandlerSCTSingleGraph
import HandlerSCTSingleOrder

/-!
Apply the single-function MaxCut construction of Sieling (ECCC
TR98-001, revision 1, §§3, 5 and 5.5). The paper's construction
and the polynomial implementation on bit strings are explicit
hypotheses, separate from the formal SAT, graph and time proofs.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.SingleBound
open SingleCut SingleSAT SingleTarget SingleTime

/-- The part of the published reduction used here. Sieling's starting
size D is 440m − |V| − 81 and the minimum is D − MaxCut. These two
inequalities avoid natural-number subtraction in the specification.
The r variables alone give the lower bound on essential tests. -/
structure Diagram (g : SingleCut.Graph) where
  root : BDD
  tests : List Var
  live : Live [root] tests
  sorted : tests.Pairwise Before
  lower : 32 * g.length ≤ tests.length
  upper : tests.length ≤ 64 * g.length + 1
  small : count [root] ≤ 440 * g.length
  realize : ∀ f, ∃ ys, ys.Perm tests ∧ problem.cost [root] ys + score f g ≤ count [root]
  extract : ∀ ys, ys.Perm tests → ∃ f, count [root] ≤ problem.cost [root] ys + score f g

abbrev Construction := ∀ g, Ready g → Diagram g

def query {g : SingleCut.Graph} (d : Diagram g) (k : Nat) : Query where
  root := d.root
  tests := d.tests
  bound := count [d.root] - k
  live := d.live
  sorted := d.sorted
  compact := by have := d.lower; have := d.small; omega
  cap := Nat.sub_le ..

theorem query_iff {g : SingleCut.Graph} (d : Diagram g) (k : Nat) (cap : k ≤ g.length) :
    Yes (query d k) ↔ Reaches g k := by
  have lb := d.live.lower
  rw [baseline d.live d.sorted] at lb
  have := d.lower
  change (∃ ys, ys.Perm d.tests ∧ problem.cost [d.root] ys ≤ count [d.root] - k) ↔ _
  constructor
  · rintro ⟨ys,p,h⟩
    obtain ⟨f,e⟩ := d.extract ys p
    exact ⟨f,by omega⟩
  · rintro ⟨f,h⟩
    obtain ⟨ys,p,e⟩ := d.realize f
    exact ⟨ys,p,by omega⟩

variable (make : Construction)

def reduce (f : CNF) : Query :=
  query (make _ (ready (encode f))) (threshold (encode f))

theorem sound (f : CNF) : Yes (reduce make f) ↔ Sat f :=
  (query_iff _ _ (by rw [graph_length,threshold]; omega)).trans (cnf_iff f)

theorem size {f : CNF} {k : Nat} (w : Width f k) :
    (reduce make f).tests.length ≤ 960 * ((k+1)*f.length) + 16129 := by
  apply Nat.le_trans (make _ (ready (encode f))).upper
  rw [graph_length]
  have := encode_length w
  omega

/-- No space condition appears in this lower bound. -/
theorem no_subexponential_decision (sat : SATEncoding) (bdd : QueryEncoding)
    (hard : SETH sat) (ipz : Sparsify sat) (efficient : Polynomial sat bdd (reduce make)) :
    ¬ Subexponential bdd :=
  no_subexponential sat bdd hard ipz (reduce make) (sound make)
    (size make) efficient

theorem no_subexponential_optimizer (sat : SATEncoding) (bdd : QueryEncoding)
    (orders : OrderEncoding) (hard : SETH sat) (ipz : Sparsify sat)
    (efficient : Polynomial sat bdd (reduce make)) (checker : PriceChecker bdd orders) :
    ¬ SubexponentialOrder bdd orders :=
  no_subexponential_order sat bdd orders hard ipz (reduce make) (sound make)
    (size make) efficient checker

#print axioms no_subexponential_optimizer

#print axioms query_iff
#print axioms sound
#print axioms size
#print axioms no_subexponential_decision
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.SingleBound
