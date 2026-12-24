import HandlerSCTSelectParse
import HandlerSCTSelectNumbers
import HandlerSCTSelectLists

/-!
A bit-stack implementation of the pivot compilation. The clause-width
bound is fixed before generating code. The outer loop processes an
arbitrary number of clauses and accumulates their pairs and signed offset.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Machine
open SingleSAT SingleTime SinglePivot

instance : Wire Gadget := ⟨fun g => bits (g.last,g.support)⟩
instance : Wire Block := ⟨fun b => bits (b.pairs,b.offset)⟩

variable {I : Type} {x : I → Bits} {f : I → CNF} {k : Nat}
  {a b : I → Block} {g : I → Gadget} {j : I → Test} {s : I → List Test}
  {gs : I → List Gadget} {z : I → Int}

theorem Build.gadget (u : Build x j) (v : Build x s) :
    Build x (fun i => Gadget.mk (j i) (s i)) := u.pair v

theorem Build.last (u : Build x g) : Build x (fun i => (g i).last) :=
  Build.fst (u := fun i => ((g i).last,(g i).support)) u

theorem Build.support (u : Build x g) : Build x (fun i => (g i).support) :=
  Build.snd (u := fun i => ((g i).last,(g i).support)) u

theorem Build.block (u : Build x gs) (v : Build x z) :
    Build x (fun i => Block.mk (gs i) (z i)) := u.pair v

theorem Build.pairs (u : Build x b) : Build x (fun i => (b i).pairs) :=
  Build.fst (u := fun i => ((b i).pairs,(b i).offset)) u

theorem Build.offset (u : Build x b) : Build x (fun i => (b i).offset) :=
  Build.snd (u := fun i => ((b i).pairs,(b i).offset)) u

theorem Build.join (u : Build x a) (v : Build x b) :
    Build x (fun i => SinglePivot.join (a i) (b i)) :=
  (u.pairs.append v.pairs).block (u.offset.intAdd v.offset)

/-- Read the distinct tests that the negative monomial stores behind its pivot.
The equations below compute that list directly. -/
private def chosen (s : List Nat) : List Test :=
  (((term s false).pairs.head?).map (·.support.tail)).getD []

private theorem chosen_cons (j : Nat) (s : List Nat) :
    chosen (j::s) = if some j ∈ chosen s then chosen s else some j :: chosen s := by
  cases s <;> rfl

private theorem chosen_mem (n : Nat) (s : List Nat) :
    some n ∈ chosen s ↔ n ∈ s := by
  induction s with
  | nil => change some n ∈ ([] : List Test) ↔ n ∈ []; simp
  | cons j s ih =>
    rw [chosen_cons]
    split
    · rename_i m
      rw [ih,List.mem_cons]
      exact ⟨.inr,fun h => h.elim (fun e => ih.mp (e.symm ▸ m)) id⟩
    simp [ih]

private theorem term_eq (s : List Nat) (p : Bool) : term s p =
    if s = [] then ⟨[],if p then 1 else -1⟩ else
    let ys := chosen s
    let ds := none::ys
    let unit := (ds.length : Int) + 1
    if p then ⟨ys.map (fun y => ⟨y,ds⟩),1-(ys.length:Int)*unit⟩
    else ⟨[⟨none,ds⟩],-unit⟩ := by
  cases s <;> rfl

variable {ns : I → List Nat} {n : I → Nat} {c : I → List Lit}

private theorem contains_bounded (u : Build x n) (v : Build x ns)
    (h : ∀ i, (ns i).length ≤ k) :
    Build x (fun i => (ns i).contains (n i)) := by
  induction k generalizing ns with
  | zero =>
    exact (Build.const x false).eq fun i => by
      simp [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (h i))]
  | succ k ih =>
    have tail := ih v.tl (fun i => by rw [List.length_tail]; have := h i; omega)
    have eq := u.natEq (v.hd 0)
    refine (v.isEmpty.cond (Build.const x false) (eq.cond (Build.const x true) tail)).eq ?_
    intro i
    cases ns i with
    | nil => rfl
    | cons j s => by_cases eq : n i = j <;> simp [eq,Ne.symm]

private theorem choose_tests (u : Build x ns) (h : ∀ i, (ns i).length ≤ k) :
    Build x (fun i => chosen (ns i)) := by
  induction k generalizing ns with
  | zero =>
    exact (Build.const x ([] : List Test)).eq fun i => by
      rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (h i))]
      rfl
  | succ k ih =>
    have bound (i) : (ns i).tail.length ≤ k := by
      rw [List.length_tail]; have := h i; omega
    have head : Build x (fun i => some ((ns i).headD 0)) := (u.hd 0).raw.push true
    have keep := contains_bounded (u.hd 0) u.tl bound
    have rest := ih u.tl bound
    refine (u.isEmpty.cond (Build.const x ([] : List Test))
      (keep.cond rest (head.cons rest))).eq ?_
    intro i
    cases ns i with
    | nil => rfl
    | cons j s => simp [chosen_cons,chosen_mem]

private theorem tagged_choices (a : Build x s) :
    Build x (fun i => (s i).map (fun v => Gadget.mk v (none::s i))) := by
  have arg := Build.extra (y := fun j : Member s => x j.val.1)
    (Build.read (fun j => j.val.2))
  have ts := (a.reindex (fun j : Member s => j.val.1)).keep (fun j => bits j.val.2)
  exact a.mapEach (g := fun i v => Gadget.mk v (none::s i))
    (arg.gadget ((Build.const _ none).cons ts))

private theorem make_term (a : Build x ns) (p : Bool) (h : ∀ i, (ns i).length ≤ k) :
    Build x (fun i => term (ns i) p) := by
  have ys := choose_tests a h
  have ds := (Build.const x none).cons ys
  have unit := ds.length.add (Build.const x 1)
  have constant := Build.const x (Block.mk [] (if p then 1 else -1))
  cases p
  · have pairs := ((Build.const x none).gadget ds).cons (Build.const x [])
    have cost := (Build.const x (0 : Int)).intSub unit.ofNat
    refine (a.isEmpty.cond constant (pairs.block cost)).eq ?_
    intro i
    simp [term_eq]
  · have cost := (Build.const x (1 : Int)).intSub (ys.length.mul unit).ofNat
    refine (a.isEmpty.cond constant ((tagged_choices ys).block cost)).eq ?_
    intro i
    simp [term_eq,Int.natCast_add,Int.natCast_mul]

/-- Recursion on the fixed clause width unrolls the three recursive
calls. Each temporary argument list grows by at most one per level. -/
private theorem expand_bounded (a : Build x ns) (b : Build x c) (p : Bool)
    (h : ∀ i, (c i).length ≤ k) {r : Nat} (bound : ∀ i, (ns i).length ≤ r) :
    Build x (fun i => expand (ns i) p (c i)) := by
  induction k generalizing c ns p r with
  | zero =>
    exact (make_term a p bound).eq fun i => by
      rw [List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (h i))]
      rfl
  | succ k ih =>
    have tail (i) : (c i).tail.length ≤ k := by
      rw [List.length_tail]; have := h i; omega
    have head := b.hd (0,false)
    have arg := head.fst.cons a
    have larger (i) : (((c i).headD (0,false)).1 :: ns i).length ≤ r+1 :=
      Nat.succ_le_succ (bound i)
    have left := ih a b.tl p tail bound
    have right := ih arg b.tl (!p) tail larger
    have no := ih arg b.tl p tail larger
    refine (b.isEmpty.cond (make_term a p bound) (head.snd.cond (left.join right) no)).eq ?_
    intro i
    cases c i with
    | nil => rfl
    | cons l ls =>
      obtain ⟨_,sign⟩ := l
      cases sign <;> rfl

theorem Build.expand (a : Build x c) (h : ∀ i, (c i).length ≤ k) :
    Build x (fun i => SinglePivot.expand [] true (c i)) :=
  expand_bounded (Build.const x []) a true h (r := 0) (fun _ => Nat.le_refl _)

private def emptyBlock : Block := ⟨[],0⟩

private theorem join_size (a b : Block) :
    (bits (SinglePivot.join a b)).length ≤ (bits a).length + (bits b).length := by
  have size (b : Block) :
      (bits b).length = 2*(bits b.pairs).length + 1 + (b.offset.natAbs + 1) := by
    change (frame (bits b.pairs) (decide (b.offset < 0) :: bits b.offset.natAbs)).length = _
    rw [frame_length,List.length_cons,bits_nat]
  rw [size,size,size,SinglePivot.join]
  simp only [bits_append,List.length_append]
  have := Int.natAbs_add_le a.offset b.offset
  omega

private theorem join_prefix (l : List Block) (a : Block) :
    (bits (l.foldl SinglePivot.join a)).length ≤ (bits l).length + (bits a).length := by
  induction l generalizing a with
  | nil => simp
  | cons b bs ih =>
    have step := ih (SinglePivot.join a b)
    have := join_size a b
    rw [List.foldl_cons,bits_cons,frame_length]
    omega

private theorem join_fold (f : CNF) (a : Block) :
    ((f.map (expand [] true)).foldl SinglePivot.join a) = SinglePivot.join a (compile f) := by
  induction f generalizing a with
  | nil => simp [compile,SinglePivot.join]
  | cons c cs ih =>
    rw [List.map_cons,List.foldl_cons,ih,compile]
    simp [SinglePivot.join,Int.add_assoc]

private theorem join_all {bs : I → List Block} (l : Build x bs) :
    Build x (fun i => (bs i).foldl SinglePivot.join emptyBlock) := by
  refine l.foldl (Build.const x emptyBlock) (fun _ => SinglePivot.join) ?_ ?_
  · have pair := Build.extra (y := fun j : (I × Block) × Block => x j.1.1)
      (Build.read (fun j => (j.1.2,j.2)))
    exact pair.fst.join pair.snd
  obtain ⟨p,bound⟩ := l.size
  refine ⟨.add p (.num (bits emptyBlock).length),?_⟩
  intro i u v e
  have cap : (bits (bs i)).length ≤ p.atN (x i).length := bound i
  rw [e,bits_append,List.length_append] at cap
  exact Nat.le_trans (join_prefix u emptyBlock) (Nat.add_le_add_right (by omega) _)

/-- Construct the actual list of gadgets and the exact signed correction.
The map creates one block per input clause. Every intermediate block in the
fold is bounded by the encoded length of that list plus the initial block. -/
theorem Build.compile (u : Build x f) (h : ∀ i, Width (f i) k) :
    Build x (fun i => SinglePivot.compile (f i)) := by
  have parts : Build x (fun i => (f i).map (SinglePivot.expand [] true)) := by
    have l := Build.extra (y := fun j : Member f => x j.val.1)
      (Build.read (fun j => j.val.2))
    exact u.mapEach (g := fun _ => SinglePivot.expand [] true)
      (l.expand (k := k) (fun j => h j.val.1 j.val.2 j.property))
  refine (join_all parts).eq (fun i => ?_)
  rw [join_fold]
  simp [SinglePivot.join,emptyBlock]

/-- The parser and the product, option, and list encodings agree on literals. -/
theorem parse_sat (f : I → CNF) : Build (fun i => SelectBits.sat (f i)) f := by
  obtain ⟨program,p,run⟩ := Parse.parse
  exact ⟨program,p,fun i => run (f i)⟩

/-- One finite stack program for all wire-format inputs of a fixed width. -/
theorem compile_time (k : Nat) :
    ∃ program : Code, ∃ p : Poly, ∀ f : CNF, Width f k →
      ∃ t, Run program (SelectBits.sat f) (bits (SinglePivot.compile f)) t ∧
        t ≤ p.atN (SelectBits.sat f).length := by
  have parser := parse_sat (fun i : {f : CNF // Width f k} => i.val)
  obtain ⟨program,p,run⟩ := parser.compile (k := k) (fun i => i.property)
  exact ⟨program,p,fun f h => run ⟨f,h⟩⟩

#print axioms Build.compile
#print axioms compile_time
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Machine
