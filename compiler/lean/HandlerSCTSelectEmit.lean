import HandlerSCTSelectTraverse
import HandlerSCTSelectLookup

/-!
Emit the shared, indexed diagram on bit stacks. Internally, the
typed list of tree encodings preserves the ordering of the postorder
pool. The output replaces each child with a unary row reference.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Machine
open SingleTime

variable {I : Type} {x y : I → Bits}

private theorem field {v : I → Nat} (a : Build x v) (rest : Can x y) :
    Can x (fun i => SelectBits.num (v i) (y i)) :=
  a.raw.append (rest.push false)

/-- Internal wrapper for a pre-encoded sequence of output bits. This
keeps a raw chunk distinct from a framed list of Boolean values. -/
private structure Chunk where
  data : Bits

private instance : Wire Chunk := ⟨Chunk.data⟩

private def concatenate (a b : Chunk) : Chunk := ⟨a.data ++ b.data⟩

private theorem chunks {f : I → List Chunk} (a : Build x f) :
    Can x (fun i => ((f i).foldl concatenate ⟨[]⟩).data) := by
  let op := fun (_ : I) => concatenate
  have first := Build.const x (Chunk.mk [])
  have lim := accum a first op a.size (by
    intro i b c m
    have le := bits_mem m
    change (b.data ++ c.data).length ≤ b.data.length + (bits (f i)).length
    rw [List.length_append]
    exact Nat.add_le_add_left (Nat.le_of_lt le) _)
  refine a.foldl first op ?_ lim
  have s := Build.extra (y := fun j : (I × Chunk) × Chunk => x j.1.1)
    (Build.read (fun j => (j.1.2,j.2)))
  exact s.fst.raw.append s.snd.raw

private theorem table {α : Type} [Wire α] {f : I → List α}
    (put : α → Bits → Bits) (emit : Can (bits (α := α)) (fun a => put a []))
    (cat : ∀ a tail, put a tail = put a [] ++ tail)
    (l : Build x f) (rest : Can x y) :
    Can x (fun i => SelectBits.table put (f i) (y i)) := by
  let item := fun a => Chunk.mk (put a [])
  have work : Fast item := emit
  have rows := chunks (l.map work)
  have fold (ls : List α) (b : Chunk) (t : Bits) :
      ((ls.map item).foldl concatenate b).data ++ t = b.data ++ ls.foldr put t := by
    induction ls generalizing b with
    | nil => rfl
    | cons v vs ih =>
      rw [List.map_cons,List.foldl_cons,ih,List.foldr_cons,cat v (vs.foldr put t)]
      simp only [concatenate,item,List.append_assoc]
  apply field l.length
  exact (rows.append rest).eq fun i => fold _ ⟨[]⟩ _

private theorem emit_name :
    Can (bits (α := Var)) (fun v => SelectBits.name v []) := by
  have v := Build.read (fun v : Var => v)
  have entry := v.snd.getD (Build.const _ (0,false))
  have detail := (entry.snd.raw.append (field entry.fst (Can.const _ []))).push true
  apply field v.fst
  apply Can.flag (b := fun v : Var => v.2.isSome) v.snd.isSome.raw
  · exact (detail.reindex Subtype.val).eq fun j => by
      rcases j with ⟨⟨i,_|⟨n,b⟩⟩,h⟩ <;> first | rfl | contradiction
  exact (Can.const _ [false]).eq fun j => by
    rcases j with ⟨⟨i,_|⟨n,b⟩⟩,h⟩ <;> first | rfl | contradiction

private instance : Wire SelectBits.Row := ⟨fun r => bits (r.test,r.lo,r.hi)⟩

private theorem emit_entry :
    Can (bits (α := SelectBits.Row)) (fun row => SelectBits.entry row []) := by
  have a := Build.read (fun r : SelectBits.Row => (r.test,r.lo,r.hi))
  exact field a.fst (field a.snd.fst (field a.snd.snd (Can.const _ [])))

private theorem emit {tests : I → List Var} {bound root : I → Nat}
    {rows : I → List SelectBits.Row} (xs : Build x tests) (b : Build x bound)
    (r : Build x root) (pool : Build x rows) :
    Can x (fun i => SelectBits.serialize ⟨tests i,bound i,root i,rows i⟩) := by
  have name (a : Var) (s : Bits) : SelectBits.name a s = SelectBits.name a [] ++ s := by
    rcases a with ⟨i,_|⟨j,b⟩⟩ <;> simp [SelectBits.name,SelectBits.num]
  have entry (a : SelectBits.Row) (s : Bits) :
      SelectBits.entry a s = SelectBits.entry a [] ++ s := by
    simp [SelectBits.entry,SelectBits.num]
  exact table _ emit_name name xs
    (field b (field r (table _ emit_entry entry pool (Can.const _ []))))

variable {d : I → BDD} {pool : I → List BDD} {xs : I → List Var}

/-- Full structural equality can be recovered from the postfix
representation when both candidates are reduced. The lookup scans
the row table and gives each nonterminal its index plus two. -/
theorem Build.reference (p : Build x pool) (node : Build x d)
    (stored : ∀ i e, e ∈ pool i → Reduced e) (good : ∀ i, Reduced (d i)) :
    Build x (fun i => SelectBits.ref (pool i) (d i)) := by
  have zero := node.sameTree (Build.const x (.leaf false : BDD)) good (fun _ => trivial)
  have one := node.sameTree (Build.const x (.leaf true : BDD)) good (fun _ => trivial)
  have ptr := p.indexBy node (fun i e m => tree_inj (stored i e m) (good i))
  have addr := ptr.add (Build.const x 2)
  apply (zero.cond (Build.const x 0) (one.cond (Build.const x 1) addr)).eq
  intro i
  cases d i with
  | leaf b => cases b <;> rfl
  | node v l r stamp =>
    simp [SelectBits.ref,SelectBits.seek_idx]

private def defaultRow : Var × BDD × BDD := ((0,none),.leaf false,.leaf false)

private theorem parts {d : BDD} (h : Reduced d) :
    Reduced ((children d).getD defaultRow).2.1 ∧
    Reduced ((children d).getD defaultRow).2.2 := by
  cases d with
  | leaf => exact ⟨trivial,trivial⟩
  | node => exact h.2.2.2.2

private theorem describe (tests : Build x xs) (p : Build x pool)
    (sub : Build x (fun i => children (d i)))
    (stored : ∀ i e, e ∈ pool i → Reduced e) (good : ∀ i, Reduced (d i)) :
    Build x (fun i => SelectBits.describe (xs i) (pool i) (d i)) := by
  have v := sub.getD (Build.const x defaultRow)
  have test := tests.indexOf v.fst
  have lo := p.reference v.snd.fst stored (fun i => (parts (good i)).1)
  have hi := p.reference v.snd.snd stored (fun i => (parts (good i)).2)
  let data (i : I) := (children (d i)).getD defaultRow
  have row : Build x (fun i => SelectBits.Row.mk ((xs i).idxOf (data i).1)
      (SelectBits.ref (pool i) (data i).2.1) (SelectBits.ref (pool i) (data i).2.2)) :=
    test.pair (lo.pair hi)
  apply (sub.isSome.cond row (Build.const x ⟨0,0,0⟩)).eq
  intro i
  dsimp only [data]
  cases d i <;> simp [children,SelectBits.describe,SelectBits.seek_idx]

/-- Transduction from the postorder pool and its root decomposition to
the exact public serialization. Roots, including both constants, are
encoded with the same reference scheme as child links. -/
theorem Build.emitFrom {q : I → PolyQuery} (r : Build x (fun i => (q i).root))
    (t : Build x (fun i => (q i).tests)) (b : Build x (fun i => (q i).bound))
    (p : Build x (fun i => SelectBits.postorder (q i).root))
    (split : Mapper x (fun i => SelectBits.postorder (q i).root)
      (fun _ e => children e)) : Can x (fun i => SelectBits.query (q i)) := by
  let pool := fun i => SelectBits.postorder (q i).root
  have good (i : I) : Reduced (q i).root := (q i).live.red _ List.mem_cons_self
  have stored (i : I) (e : BDD) (h : e ∈ pool i) : Reduced e :=
    reach_red (good i) (SelectBits.mem_postorder.mp h)
  have root := p.reference r stored good
  have rows := p.mapEach (g := fun i => SelectBits.describe (q i).tests (pool i))
    (describe (t.outer pool) (p.outer pool) split
      (fun i => stored i.val.1) (fun i => stored i.val.1 _ i.property))
  exact emit t b root rows

#print axioms Build.reference
#print axioms Build.emitFrom

/-- Emit the shared DAG using only the root, support and bound. Proof
fields of the query are needed to justify the computation and never
appear on the stacks. -/
theorem Build.query {q : I → PolyQuery} (r : Build x (fun i => (q i).root))
    (t : Build x (fun i => (q i).tests)) (b : Build x (fun i => (q i).bound)) :
    Can x (fun i => SelectBits.query (q i)) := by
  have good (i : I) : Reduced (q i).root := (q i).live.red _ List.mem_cons_self
  let pool := fun i => SelectBits.postorder (q i).root
  refine Build.emitFrom (q := q) r t b (r.postorder good) ?_
  exact (mapperEl x pool).splitTree fun i =>
    reach_red (good i.val.1) (SelectBits.mem_postorder.mp i.property)

#print axioms Build.query
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Machine
