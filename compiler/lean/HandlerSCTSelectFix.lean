import HandlerSCTSelectTree
import HandlerSCTSelectRoot

/-!
Restrict a reduced input diagram in one pass over its postfix tokens.
For a fixed test we keep the selected child. Otherwise we rebuild the
decision, eliminating nodes with equal restricted children. The wire
comparison is exact on those children by reduction and tree injectivity.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Machine
open SingleTime

namespace Restrict

variable {d l r : BDD} {v : Var}

private theorem after_fix (a : Env) (pre : List Var) (rd : Reduced d) (h : After v d) :
    After v (Bank.fixBits a pre d) := by
  induction pre generalizing d with
  | nil => exact h
  | cons x xs ih =>
    exact ih (cofactor_reduced x (a x) rd) ((Bank.cofactor_weight x (a x) rd).1 v h)

def select (a pre : List Var) (v : Var) (l r : BDD) :=
  if pre.contains v then
    if a.contains v then r else l
  else if bits l == bits r then l else BDD.node v l r (nodeHash v l r)

private theorem equal_mk (v : Var) (hl : Reduced l) (hr : Reduced r) :
    (if bits l == bits r then l else BDD.node v l r (nodeHash v l r)) =
      ROBDD.mk v l r := by
  unfold ROBDD.mk
  have same : bits l == bits r ↔ l = r :=
    beq_iff_eq.trans ⟨tree_inj hl hr,congrArg bits⟩
  simp only [same]

private theorem leaf (a : Env) (pre : List Var) (b : Bool) :
    BDD.leaf b = Bank.fixBits a pre (.leaf b) := by
  obtain ⟨r,_,eq⟩ := Bank.fixBits_spec a pre (d := .leaf b) trivial
  exact canonical trivial r (fun x => (eq x).symm)

private theorem node (a pre : List Var) {stamp : UInt64}
    (rd : Reduced (.node v l r stamp)) :
    select a pre v (Bank.fixBits a.contains pre l) (Bank.fixBits a.contains pre r) =
      Bank.fixBits a.contains pre (.node v l r stamp) := by
  obtain ⟨reduced,_,eq⟩ := Bank.fixBits_spec a.contains pre rd
  obtain ⟨_,_,al,ar,rl,rr⟩ := rd
  obtain ⟨hl,_,el⟩ := Bank.fixBits_spec a.contains pre rl
  obtain ⟨hr,_,er⟩ := Bank.fixBits_spec a.contains pre rr
  rw [select,equal_mk v hl hr]
  refine canonical ?_ reduced ?_
  · split
    · split
      · exact hr
      exact hl
    exact mk_reduced hl hr (after_fix _ _ rl al) (after_fix _ _ rr ar)
  intro b
  rw [eq,eval]
  by_cases hit : v ∈ pre
  · rw [if_pos (List.contains_iff_mem.mpr hit),mix_left hit]
    cases e : a.contains v <;> simp [el,er]
  rw [if_neg (fun h => hit (List.contains_iff_mem.mp h)),eval_mk,el,er]
  simp [mix,hit]

def read (a pre : List Var) (s : List BDD) : Token → List BDD
  | (none,b) => .leaf b :: s
  | (some v,_) =>
    let l := s.tail.headD (.leaf false)
    let r := s.headD (.leaf false)
    select a pre v l r :: s.tail.tail

theorem read_tokens (a pre : List Var) (s : List BDD) (h : Reduced d) :
    (tokens d).foldl (read a pre) s = Bank.fixBits a.contains pre d :: s := by
  induction d generalizing s with
  | leaf b =>
    change BDD.leaf b :: s = _
    exact congrArg (fun t => t::s) (leaf a.contains pre b)
  | node v l r stamp il ir =>
    have ⟨_,_,_,_,rl,rr⟩ := h
    rw [tokens,List.foldl_append,List.foldl_append,il _ rl,ir _ rr]
    exact congrArg (fun b => b :: s) (node a pre h)

private theorem selected_size (a pre : List Var) (v : Var) (l r : BDD) :
    (bits (select a pre v l r)).length ≤ (bits l).length + (bits r).length +
      (4*(bits v).length + 9) := by
  unfold select
  split
  · split <;> omega
  split
  · omega
  exact Nat.le_of_eq (bits_node ..)

/-- Uniform bound for every token, including on stacks outside the
well-formed paths used by the correctness proof. -/
theorem read_size (a pre : List Var) (s : List BDD) (t : Token) :
    (bits (read a pre s t)).length ≤ (bits s).length + 4*(bits t).length + 40 := by
  rcases t with ⟨_|w,b⟩
  · simp [read];omega
  have v : (bits (some w)).length = (bits w).length+1 := rfl
  have cap := selected_size a pre w (s.tail.headD (.leaf false)) (s.headD (.leaf false))
  match s with
  | [] | [_] | _::_::_ => simp [read,v] at cap ⊢;omega

/-- The restriction cannot enlarge the encoded tree. This bound can be
used for a surrounding fold even if several inputs pick the same root. -/
theorem output_size (a pre : List Var) (rd : Reduced d) :
    (bits (Bank.fixBits a.contains pre d)).length ≤ (bits d).length := by
  induction d with
  | leaf b => rw [← leaf a.contains pre]; exact Nat.le_refl _
  | node v l r stamp il ir =>
    rw [← node a pre rd,bits_node]
    exact Nat.le_trans (selected_size ..)
      (Nat.add_le_add_right (Nat.add_le_add (il rd.2.2.2.2.1) (ir rd.2.2.2.2.2)) _)

end Restrict

variable {I : Type} {x : I → Bits} {a pre : I → List Var}
    {d : I → BDD} {s : I → List BDD} {t : I → Token}

private theorem Build.restrictToken (u : Build x a) (p : Build x pre)
    (stack : Build x s) (tok : Build x t) :
    Build x (fun i => Restrict.read (a i) (pre i) (s i) (t i)) := by
  have v := tok.fst.getD (Build.const _ (0,none))
  have l := stack.tl.hd (.leaf false)
  have r := stack.hd (.leaf false)
  have rebuilt := (l.compare r).cond l (v.node l r)
  have selected := (p.contains v).cond ((u.contains v).cond r l) rebuilt
  apply (tok.fst.isSome.cond (selected.cons stack.tl.tl) (tok.snd.leaf.cons stack)).eq
  intro i
  rcases t i with ⟨_|_,_⟩ <;> rfl

private theorem Build.restrictScan {ts : I → List Token} (u : Build x a) (p : Build x pre)
    (stream : Build x ts) :
    Build x (fun i => (ts i).foldl (Restrict.read (a i) (pre i)) []) := by
  let empty := Build.const x ([] : List BDD)
  apply stream.foldl empty (fun i => Restrict.read (a i) (pre i))
  · let key := fun j : (I × List BDD) × Token => j.1.1
    let data := fun j : (I × List BDD) × Token => (j.1.2,j.2)
    have pair := (Build.read data).extra (y := fun j => x (key j))
    exact ((u.reindex key).keep (fun j => bits (data j))).restrictToken
      ((p.reindex key).keep (fun j => bits (data j))) pair.fst pair.snd
  apply accum stream empty _ (((Small.const x 4).mul stream.size).add (.const x 40))
  intro i state tok m
  have := bits_mem m
  have := Restrict.read_size (a i) (pre i) state tok
  omega

/-- Compute the simultaneous prefix restriction. All three inputs may
vary and the prefix may repeat or omit tests. -/
theorem Build.fixBits (u : Build x a) (p : Build x pre) (r : Build x d)
    (rd : ∀ i, Reduced (d i)) :
    Build x (fun i => Bank.fixBits (fun v => (a i).contains v) (pre i) (d i)) := by
  apply ((u.restrictScan p r.tokensOf).hd (.leaf false)).eq
  intro i
  rw [Restrict.read_tokens _ _ _ (rd i)]
  rfl

#print axioms Restrict.read_tokens
#print axioms Restrict.read_size
#print axioms Restrict.output_size
#print axioms Build.fixBits
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Machine
