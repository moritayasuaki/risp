import HandlerSCTBDD

/-!
Depth-first branch and bound over all orders of a finite variable list.
A step fixes the next variable and charges the cost of that level. A
bound estimates the cheapest possible completion of a partial order.
The input order supplies the initial incumbent. Ties retain it.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact

structure Problem (σ : Type) where
  step : σ → Var → Nat × σ
  bound : σ → List Var → Nat

structure Answer where
  order : List Var
  cost : Nat
  /-- Number of prefixes entered, including the empty prefix. -/
  visited : Nat
  /-- Number of subtrees skipped, including non-improving leaves. -/
  pruned : Nat
  deriving Repr

namespace Problem
variable {σ : Type} (p : Problem σ)

def cost (p : Problem σ) (s : σ) : List Var → Nat
  | [] => 0
  | x :: xs =>
    let b := p.step s x
    b.1 + p.cost b.2 xs

/-- Test the bound again after each child improves the incumbent.
If it is tight, skip every remaining sibling without computing a step. -/
private def siblings (limit : Nat) (visit : Var → Answer → Answer) :
    List Var → Answer → Answer
  | [], best => best
  | x :: xs, best =>
    if best.cost ≤ limit then {best with pruned := best.pruned + xs.length + 1}
    else siblings limit visit xs (visit x best)

/-- The first argument is exactly the number of unplaced variables.
Only the current path is stored, in reverse order for constant-time push. -/
private def search (p : Problem σ) : Nat → σ → List Var → Nat → List Var → Answer → Answer
  | 0, _, _, used, rev, best =>
    if used < best.cost then ⟨rev.reverse,used,best.visited+1,best.pruned⟩
    else {best with visited := best.visited+1, pruned := best.pruned+1}
  | n+1, s, xs, used, rev, best =>
    let visit := fun x a =>
      let b := p.step s x
      p.search n b.2 (xs.erase x) (used + b.1) (x :: rev) a
    siblings (used + p.bound s xs) visit xs {best with visited := best.visited+1}

def solve (s : σ) (xs : List Var) : Answer :=
  p.search xs.length s xs 0 [] ⟨xs, p.cost s xs, 0, 0⟩

/-- An incumbent need not come from this subtree. The predicate P
tracks feasibility with respect to the *original* problem. -/
private theorem siblings_spec (P : List Var → Nat → Prop)
    (s : σ) (xs : List Var) (used limit : Nat) (visit : Var → Answer → Answer)
    (lower : ∀ ys, ys.Perm xs → limit ≤ used + p.cost s ys)
    (child : ∀ x ∈ xs, ∀ a : Answer, P a.order a.cost →
      let b := visit x a
      P b.order b.cost ∧ b.cost ≤ a.cost ∧ ∀ ys, (x :: ys).Perm xs →
        b.cost ≤ used + p.cost s (x :: ys))
    (choices : List Var) (sub : choices ⊆ xs) (a : Answer) (ha : P a.order a.cost) :
    let b := siblings limit visit choices a
    P b.order b.cost ∧ b.cost ≤ a.cost ∧ ∀ x ∈ choices, ∀ ys, (x :: ys).Perm xs →
      b.cost ≤ used + p.cost s (x :: ys) := by
  induction choices generalizing a with
  | nil => exact ⟨ha,Nat.le_refl _,by simp⟩
  | cons x more ih =>
    rw [siblings]
    split
    · rename_i stop
      exact ⟨ha,Nat.le_refl _,fun _ _ _ perm => Nat.le_trans stop (lower _ perm)⟩
    · obtain ⟨hx,tail⟩ := List.cons_subset.mp sub
      obtain ⟨ok,improve,first⟩ := child x hx a ha
      obtain ⟨good,better,rest⟩ := ih tail _ ok
      refine ⟨good,Nat.le_trans better improve,?_⟩
      intro y hy ys perm
      rcases List.mem_cons.mp hy with rfl | later
      · exact Nat.le_trans better (first ys perm)
      · exact rest _ later ys perm

private theorem search_spec (I : σ → List Var → Prop)
    (next : ∀ t v ys zs, I t ys → (v :: zs).Perm ys → I (p.step t v).2 zs)
    (lower : ∀ t ys zs, I t ys → zs.Perm ys → p.bound t ys ≤ p.cost t zs)
    (P : List Var → Nat → Prop) (n : Nat)
    (s : σ) (xs : List Var) (used : Nat) (rev : List Var) (a : Answer)
    (len : xs.length = n) (valid : I s xs) (ha : P a.order a.cost)
    (feasible : ∀ ys, ys.Perm xs → P (rev.reverse ++ ys) (used + p.cost s ys)) :
    let b := p.search n s xs used rev a
    P b.order b.cost ∧ b.cost ≤ a.cost ∧ ∀ ys, ys.Perm xs → b.cost ≤ used + p.cost s ys := by
  induction n generalizing s xs used rev a with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp len
    rw [search]
    split
    · rename_i lt
      refine ⟨by simpa [cost] using feasible [] .rfl,Nat.le_of_lt lt,?_⟩
      intro ys perm
      simp [perm.eq_nil,cost]
    · rename_i ge
      refine ⟨ha,Nat.le_refl _,?_⟩
      intro ys perm
      simpa [perm.eq_nil,cost] using Nat.le_of_not_gt ge
  | succ n ih =>
    let visit := fun x b =>
      p.search n (p.step s x).2 (xs.erase x) (used + (p.step s x).1) (x :: rev) b
    have child (x) (hx : x ∈ xs) (b : Answer) (hb : P b.order b.cost) :
        P (visit x b).order (visit x b).cost ∧ (visit x b).cost ≤ b.cost ∧
          ∀ ys, (x :: ys).Perm xs → (visit x b).cost ≤ used + p.cost s (x :: ys) := by
      have perm := List.perm_cons_erase hx
      have count : (xs.erase x).length = n := by rw [List.length_erase_of_mem hx,len]; rfl
      have extend (ys : List Var) (h : ys.Perm (xs.erase x)) :
          P ((x :: rev).reverse ++ ys) (used + (p.step s x).1 + p.cost (p.step s x).2 ys) := by
        simpa only [List.reverse_cons,List.append_assoc,List.singleton_append,cost,Nat.add_assoc]
          using feasible (x :: ys) ((h.cons x).trans perm.symm)
      obtain ⟨ok,better,opt⟩ := ih _ _ _ _ b count (next _ _ _ _ valid perm.symm) hb extend
      refine ⟨ok,better,fun ys h => ?_⟩
      simpa only [cost,Nat.add_assoc] using opt ys (h.trans perm).cons_inv
    obtain ⟨ok,better,opt⟩ := p.siblings_spec P s xs used (used + p.bound s xs) visit
      (fun ys perm => Nat.add_le_add_left (lower s xs ys valid perm) used) child
      xs (fun _ h => h) {a with visited := a.visited + 1} ha
    rw [search]
    refine ⟨ok,better,?_⟩
    rintro (_ | ⟨x,ys⟩) perm
    · have := perm.length_eq
      simp [len] at this
    · exact opt x (perm.mem_iff.mp List.mem_cons_self) ys perm

/-- Exactness for every admissible bound on the reachable states.
The invariant may, for example, track the support of residual roots. -/
theorem optimal_of (s : σ) (xs : List Var)
    (I : σ → List Var → Prop) (init : I s xs)
    (next : ∀ t v ys zs, I t ys → (v :: zs).Perm ys → I (p.step t v).2 zs)
    (lower : ∀ t ys zs, I t ys → zs.Perm ys → p.bound t ys ≤ p.cost t zs) :
    let a := p.solve s xs
    a.order.Perm xs ∧ a.cost = p.cost s a.order ∧ ∀ ys, ys.Perm xs → a.cost ≤ p.cost s ys := by
  let P := fun (ys : List Var) (k : Nat) => ys.Perm xs ∧ k = p.cost s ys
  obtain ⟨⟨perm,eq⟩,_,opt⟩ := p.search_spec I next lower P xs.length s xs 0 []
    ⟨xs,p.cost s xs,0,0⟩ rfl init ⟨.rfl,rfl⟩ (fun ys h => ⟨h,Nat.zero_add _⟩)
  exact ⟨perm,eq,fun ys h => Nat.le_trans (opt ys h) (Nat.le_of_eq (Nat.zero_add _))⟩

theorem optimal (s : σ) (xs : List Var)
    (h : ∀ t ys zs, zs.Perm ys → p.bound t ys ≤ p.cost t zs) :
    let a := p.solve s xs
    a.order.Perm xs ∧ a.cost = p.cost s a.order ∧ ∀ ys, ys.Perm xs → a.cost ≤ p.cost s ys :=
  p.optimal_of s xs (fun _ _ => True) trivial (by simp) (fun t ys zs _ => h t ys zs)

#print axioms optimal_of
#print axioms optimal

end Problem
end Risp.HandlerGroup.SizeChange.ROBDD.Exact
