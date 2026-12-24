import HandlerSCTSingleCosts
import HandlerSCTSingleSpeed

/-!
Composition of the pair prices, tag separation, and the single-output
selector. The structures specify the two geometric steps of the paper
argument. No SAT predicate appears in those specifications. A complete
mechanization would still have to construct these witnesses and their
encoded machine implementations.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.SingleCompose
open SingleSAT SinglePivot SingleCosts SingleTime

/-- Duplicating an entire clause cannot change satisfiability. Removing
copies before compilation bounds the multiplicity of the generated pairs. -/
theorem dedup (f : CNF) : Sat f.eraseDups ↔ Sat f := by
  simp [Sat,List.mem_eraseDups]

theorem width {f : CNF} {k : Nat} (w : Width f k) : Width f.eraseDups k :=
  fun c h => w c (List.mem_eraseDups.mp h)

/-- Tag-only nodes and guard roots contribute fixed cost base.
When a tag precedes a data test, at least half the spare tags give
new residuals. The other case charges the separate pair diagrams. -/
structure Tagged (gs : List Gadget) (k : Nat) where
  ds : List BDD
  xs : List Var
  live : Live ds xs
  sorted : xs.Pairwise Before
  base : Nat
  spare : Nat
  room : 2 * ((k+2) * gs.length + 1) ≤ spare
  place : ∀ o, ∃ ys, ys.Perm xs ∧ (problem.cost ds ys : Int) ≤ base + total o gs
  project : ∀ ys, ys.Perm xs →
    2 * base + spare ≤ 2 * problem.cost ds ys ∨
    ∃ o, (base : Int) + total o gs ≤ problem.cost ds ys

/-- Cost obligations for attaching one data root to each selected
guard edge. The extra decision represents the common enable bit.
A premature data test must exceed the known data budget. -/
structure Wrapped (ds : List BDD) (xs : List Var) where
  q : PolyQuery
  guardCost : Nat
  place : ∀ ys, ys.Perm xs → ∃ zs, zs.Perm q.tests ∧
    problem.cost [q.root] zs ≤ guardCost + 1 + problem.cost ds ys
  project : ∀ zs, zs.Perm q.tests →
    guardCost + 1 + count ds < problem.cost [q.root] zs ∨
    ∃ ys, ys.Perm xs ∧ guardCost + 1 + problem.cost ds ys ≤ problem.cost [q.root] zs

theorem unwrap {ds xs} (live : Live ds xs) (sorted : xs.Pairwise Before) (w : Wrapped ds xs) :
    w.q.Yes ↔ ∃ ys, ys.Perm xs ∧ w.guardCost + 1 + problem.cost ds ys ≤ w.q.bound := by
  constructor
  · rintro ⟨zs,p,small⟩
    rcases w.project zs p with high|⟨ys,perm,le⟩
    · exact ⟨xs,.rfl,by rw [baseline live sorted]; omega⟩
    exact ⟨ys,perm,Nat.le_trans le small⟩
  · rintro ⟨ys,p,low⟩
    obtain ⟨zs,perm,cost⟩ := w.place ys p
    exact ⟨zs,perm,Nat.le_trans cost low⟩

theorem project_costs {f : CNF} {k : Nat} (h : Width f k)
    (t : Tagged (compile f).pairs k) (ys : List Var) (p : ys.Perm t.xs) :
    ∃ o, (t.base : Int) + total o (compile f).pairs ≤ problem.cost t.ds ys := by
  rcases t.project ys p with high | low
  · refine ⟨naming,?_⟩
    rw [total_eq naming h]
    have := (price_bound naming (compile_bounds h).2).2
    have := t.room
    omega
  exact low

/-- The encoder supplies geometry and a numerical threshold. The
equivalence to SAT is derived from the price calculation below. -/
structure Layout (f : CNF) (k : Nat) where
  tags : Tagged (compile f).pairs k
  single : Wrapped tags.ds tags.xs
  budget : (single.q.bound : Int) + (compile f).offset =
    (single.guardCost : Int) + 1 + tags.base

theorem correct {f : CNF} {k : Nat} (h : Width f k) (r : Layout f k) :
    r.single.q.Yes ↔ Sat f := by
  rw [unwrap r.tags.live r.tags.sorted r.single,sat_iff h]
  have := r.budget
  constructor
  · rintro ⟨ys,p,small⟩
    obtain ⟨o,le⟩ := project_costs h r.tags ys p
    exact ⟨o,by omega⟩
  · rintro ⟨o,small⟩
    obtain ⟨ys,p,le⟩ := r.tags.place o
    exact ⟨ys,p,by omega⟩

/-- The remaining implementation obligation for the explicit DAG
encoding. The same finite program works for all inputs at fixed width. -/
def Packaged (sat : SATEncoding) (bdd : PolyEncoding) : Prop :=
  ∀ k, ∃ (degree c : Nat) (producer : Code) (poly : Poly), ∀ f, Width f k →
    ∃ (r : Layout f.eraseDups k) (t : Nat),
      let q := r.single.q
      Run producer (sat f) (pack [bdd q]) t ∧
      q.Compact degree ∧ q.tests.length ≤ arity f + c * (arity f + 2).log2 ∧
      t + (pack [bdd q]).length + (q.tests.length + (bdd q).length) ≤ poly.atN (input sat f)

theorem tight {sat bdd} (h : Packaged sat bdd) : Tight sat bdd := by
  intro k
  obtain ⟨degree,c,producer,p,make⟩ := h k
  refine ⟨degree,c,producer,p,?_⟩
  intro f fw
  obtain ⟨r,t,run,info⟩ := make f fw
  exact ⟨r.single.q,t,run,(correct (width fw) r).trans (dedup f),info⟩

/-- An arbitrary fixed positive saving in the exponent is impossible
uniformly across polynomial node bounds, subject to the stated hypotheses. -/
theorem lower_bound {sat bdd orders}
    (hard : SETH sat) (layout : Packaged sat bdd)
    (check : ∀ degree, PolyPriceChecker bdd orders degree)
    (d : Nat) (hd : d ≥ 2) : ∃ degree, ¬ FastOrderRate bdd orders degree d :=
  no_faster_order sat bdd orders hard (tight layout) check d hd

#print axioms correct
#print axioms tight
#print axioms lower_bound
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.SingleCompose
