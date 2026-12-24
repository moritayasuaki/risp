import HandlerSCTSinglePivot
import HandlerSCTSinglePair

/-!
Use a fixed input order for the actual reduced conjunctions. The
candidate permutation is induced by the pivot order. The sum of the
separate two-root charges decides the original SAT instance.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.SingleCosts
open SingleSAT SinglePivot

def index : Test → Nat
  | none => 0
  | some i => i+1

def naming : Order := ⟨index,by intro a b; cases a <;> cases b <;> simp [index]⟩

def label (v : Test) : Var := (index v,none)

def sorted (o : Order) (vs : List Test) :=
  vs.mergeSort (fun u v => decide (o.rank u ≤ o.rank v))

def tests (o : Order) (g : Gadget) := (sorted o g.support).map label

def roots (g : Gadget) : List BDD :=
  [Barrier.chain true (tests naming g),Barrier.atom (label g.last)]

def charge (o : Order) (g : Gadget) : Int :=
  problem.cost (roots g) (tests o g)

def total (o : Order) (gs : List Gadget) := (gs.map (charge o)).sum

private theorem perm (o : Order) (vs : List Test) : (sorted o vs).Perm vs :=
  List.mergeSort_perm ..

private theorem by_rank (o : Order) (vs : List Test) :
    (sorted o vs).Pairwise fun a b => o.rank a ≤ o.rank b := by
  have := List.pairwise_mergeSort (le := fun a b => decide (o.rank a ≤ o.rank b))
    (by simp; intro a b c; omega) (by simp; intro a b; omega) vs
  exact this.imp fun h => of_decide_eq_true h

theorem stored {g : Gadget} {k : Nat} (ok : SinglePivot.Valid k g) : (tests naming g).Pairwise Before := by
  have nd := ok.2.1.perm (perm naming g.support).symm
  rw [tests,List.pairwise_map]
  apply ((by_rank naming g.support).and nd).imp
  intro a b pair
  exact .inl (Nat.lt_of_le_of_ne pair.1 (fun h => pair.2 (naming.unique a b h)))

private theorem maximum (o : Order) {xs : List Test} (ne : xs ≠ [])
    (h : xs.Pairwise fun a b => o.rank a ≤ o.rank b) :
    ∀ x ∈ xs, o.rank x ≤ o.rank (xs.getLast ne) := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => simp
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.pairwise_cons.mp h
      intro v mem
      rcases List.mem_cons.mp mem with rfl|m
      · exact head _ (List.getLast_mem (show y::ys ≠ [] by simp))
      · exact ih (by simp) tail _ m

private theorem discount (o : Order) {g : Gadget} {k : Nat} (ok : SinglePivot.Valid k g) :
    (tests o g).getLast? = some (label g.last) ↔ lastIn o g.support g.last = true := by
  have p := perm o g.support
  have m := p.symm.subset ok.1
  have ne : sorted o g.support ≠ [] := by intro e; rw [e] at m; contradiction
  let w := (sorted o g.support).getLast ne
  have top : ∀ x ∈ g.support, o.rank x ≤ o.rank w :=
    fun x mem => maximum o ne (by_rank o _) x (p.symm.subset mem)
  simp only [tests,List.getLast?_map,List.getLast?_eq_some_getLast ne,Option.map_some,
    Option.some.injEq,lastIn,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro eq
    have same : w = g.last := naming.unique _ _ (congrArg Prod.fst eq)
    exact same ▸ top
  · intro h
    have le := h w (p.subset (List.getLast_mem ne))
    exact congrArg label (o.unique _ _ (Nat.le_antisymm le (top g.last ok.1)))

theorem charge_eq (o : Order) {g : Gadget} {k : Nat} (ok : SinglePivot.Valid k g) :
    charge o g = Price o g := by
  have src := perm naming g.support
  have dst := perm o g.support
  have len : (tests naming g).length = g.support.length := by rw [tests,List.length_map,src.length_eq]
  have ord : (tests o g).Perm (tests naming g) := (dst.trans src.symm).map label
  have m : label g.last ∈ tests naming g := List.mem_map_of_mem (src.symm.subset ok.1)
  have big : 2 ≤ (tests naming g).length := len.symm ▸ ok.2.2.1
  unfold charge roots Price
  rw [SinglePair.pair_price (stored ok) ord m big,ord.length_eq,len]
  simp only [discount o ok]
  split <;> omega

theorem total_eq (o : Order) {f : CNF} {k : Nat} (h : Width f k) :
    total o (compile f).pairs = ((compile f).pairs.map (Price o)).sum := by
  unfold total
  rw [List.map_congr_left (fun g m => charge_eq o ((compile_bounds h).2 g m))]

theorem sat_iff {f : CNF} {k : Nat} (h : Width f k) :
    Sat f ↔ ∃ o : Order, total o (compile f).pairs ≤ -(compile f).offset := by
  simp only [total_eq _ h,compile_iff]

#print axioms charge_eq
#print axioms sat_iff
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.SingleCosts
