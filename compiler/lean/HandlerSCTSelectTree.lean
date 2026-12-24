import HandlerSCTSelectLookup
import HandlerSCTSelectNumbers

/-! Explicit postfix representation. Reconstructing node stamps is
deterministic on reduced trees, so the machine need not hash anything. -/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Machine
open SingleTime

variable {I J : Type} {x y z : I → Bits}

abbrev Token := Option Var × Bool

def tokens : BDD → List Token
  | .leaf b => [(none,b)]
  | .node v l r _ => tokens l ++ tokens r ++ [(some v,false)]

instance : Wire BDD := ⟨fun d => bits (tokens d)⟩

theorem bits_tree (d : BDD) : bits d = bits (tokens d) := rfl
@[simp] theorem bits_leaf (b : Bool) : (bits (BDD.leaf b)).length = 5 := rfl
@[simp] theorem bits_node (v : Var) (l r : BDD) (s : UInt64) :
    (bits (BDD.node v l r s)).length = (bits l).length + (bits r).length +
      (4*(bits v).length + 9) := by
  have sz : (bits (some v)).length = (bits v).length+1 := rfl
  simp only [bits_tree,tokens,bits_append,List.length_append,bits_cons,bits_pair,
    frame_length,bits_bool,sz,bits_nil,List.length_cons,List.length_nil]
  omega

variable {b : I → Bool} {v : I → Var} {l r : I → BDD}

theorem Build.leaf (a : Build x b) : Build x (fun i => BDD.leaf (b i)) :=
  ((Build.const _ (none : Option Var)).pair a).cons (Build.const _ [])

theorem Build.node (a : Build x v) (p : Build x l) (q : Build x r) :
    Build x (fun i => BDD.node (v i) (l i) (r i) (nodeHash (v i) (l i) (r i))) := by
  have lo : Build x (fun i => tokens (l i)) := p
  have hi : Build x (fun i => tokens (r i)) := q
  exact (lo.append hi).append ((a.some.pair (Build.const _ false)).cons (Build.const _ []))

def readToken (s : List BDD) : Token → List BDD
  | (none,b) => BDD.leaf b :: s
  | (some v,_) =>
    let r := s.headD (.leaf false)
    let l := s.tail.headD (.leaf false)
    BDD.node v l r (nodeHash v l r) :: s.tail.tail

theorem read_tree {d : BDD} (h : Reduced d) (s : List BDD) :
    (tokens d).foldl readToken s = d::s := by
  induction d generalizing s with
  | leaf => rfl
  | node v l r stamp il ir =>
    obtain ⟨eq,_,_,_,hl,hr⟩ := h
    rw [tokens,List.foldl_append,List.foldl_append,il hl,ir hr,eq]
    rfl

theorem tree_inj {d e : BDD} (hd : Reduced d) (he : Reduced e)
    (eq : bits d = bits e) : d = e := by
  have t := ExactWire.unique (tokens d) (tokens e) eq
  have u := read_tree hd []
  rw [t,read_tree he] at u
  exact (List.cons.inj u).1.symm


theorem Build.sameTree (p : Build x l) (q : Build x r) (hl : ∀ i, Reduced (l i))
    (hr : ∀ i, Reduced (r i)) : Build x (fun i => l i == r i) := by
  apply (p.compare q).eq
  intro i
  rw [Bool.eq_iff_iff,beq_iff_eq,beq_iff_eq]
  exact ⟨tree_inj (hl i) (hr i),congrArg bits⟩

theorem Build.mk (a : Build x v) (p : Build x l) (q : Build x r)
    (hl : ∀ i, Reduced (l i)) (hr : ∀ i, Reduced (r i)) :
    Build x (fun i => ROBDD.mk (v i) (l i) (r i)) :=
  ((p.sameTree q hl hr).cond p (a.node p q)).eq fun i => by simp [ROBDD.mk]

theorem Build.eraseReduced {u : I → List BDD} (l : Build x u)
    (good : ∀ i d, d ∈ u i → Reduced d) : Build x (fun i => (u i).eraseDups) :=
  l.removeCopies.eq fun i => removed _ (fun _ ma _ mb => tree_inj (good i _ ma) (good i _ mb))

def children : BDD → Option (Var × BDD × BDD)
  | .leaf _ => none
  | .node v l r _ => some (v,l,r)

theorem Build.tokensOf (p : Build x l) : Build x (fun i => tokens (l i)) := p

theorem size_node (v : Var) (l r : BDD) (s : UInt64) :
    (bits l).length + (bits r).length < (bits (BDD.node v l r s)).length := by
  rw [bits_node]
  omega
