import HandlerSCTSingleSpeed

/-!
A self-delimiting bit representation of single-root instances using
one row per reachable nonterminal. Variable names occur only in the
support table. Each row stores a test index and two child references.
Fields use unary coding for simple bit bounds on densely named inputs.

The decoder recovers the data of every legal instance. Its default
values on malformed inputs have no interpretation as certificates.
Bit lengths refer to this representation and exclude machine running
time for constructing the DAG or checking prices.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.SelectBits
open SingleTime

def num (n : Nat) (rest : Bits) : Bits := List.replicate n true ++ false :: rest

def readNum : Bits → Nat × Bits
  | [] => (0,[])
  | false::s => (0,s)
  | true::s =>
    let p := readNum s
    (p.1 + 1,p.2)

@[simp] theorem read_num (n : Nat) (s : Bits) : readNum (num n s) = (n,s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show num (n+1) s = true :: num n s from by simp [num,List.replicate_succ],readNum,ih]

@[simp] theorem num_length (n : Nat) (s : Bits) :
    (num n s).length = n + 1 + s.length := by
  simp only [num,List.length_append,List.length_replicate,List.length_cons]; omega

private def name (v : Var) (s : Bits) : Bits :=
  num v.1 (match v.2 with
    | none => false :: s
    | some (i,b) => true :: b :: num i s)

private def readName (s : Bits) : Var × Bits :=
  let p := readNum s
  match p.2 with
  | true :: b :: rest =>
    let q := readNum rest
    ((p.1,some (q.1,b)),q.2)
  | rest => ((p.1,none),rest.tail)

@[simp] private theorem read_name (v : Var) (s : Bits) : readName (name v s) = (v,s) := by
  rcases v with ⟨i,_|⟨j,b⟩⟩ <;> simp [readName,name]

def table {α : Type} (put : α → Bits → Bits) (xs : List α) (s : Bits) : Bits :=
  num xs.length (xs.foldr put s)

private def unpack {α : Type} (get : Bits → α × Bits) : Nat → Bits → List α × Bits
  | 0,s => ([],s)
  | n+1,s =>
    let p := get s
    let q := unpack get n p.2
    (p.1 :: q.1,q.2)

def readTable {α : Type} (get : Bits → α × Bits) (s : Bits) : List α × Bits :=
  let p := readNum s
  unpack get p.1 p.2

theorem read_table {α : Type} {put : α → Bits → Bits} {get : Bits → α × Bits}
    (ok : ∀ a s, get (put a s) = (a,s)) (xs : List α) (s : Bits) :
    readTable get (table put xs s) = (xs,s) := by
  simp only [readTable,table,read_num]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [unpack,ok,ih]

theorem table_size {α : Type} {put : α → Bits → Bits}
    {xs : List α} (width : Nat) (s : Bits)
    (small : ∀ a ∈ xs, ∀ rest, (put a rest).length ≤ width + rest.length) :
    (table put xs s).length ≤ (width+1) * xs.length + 1 + s.length := by
  suffices (xs.foldr put s).length ≤ width * xs.length + s.length by
    rw [table,num_length,Nat.succ_mul]
    omega
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun a m => small _ (List.mem_cons_of_mem _ m))
    have top := small x List.mem_cons_self (xs.foldr put s)
    rw [List.foldr_cons,List.length_cons,Nat.mul_succ]
    omega

structure Row where
  test : Nat
  lo : Nat
  hi : Nat
  deriving Repr, DecidableEq

private def entry (r : Row) (s : Bits) := num r.test (num r.lo (num r.hi s))

private def readEntry (s : Bits) : Row × Bits :=
  let t := readNum s
  let l := readNum t.2
  let r := readNum l.2
  (⟨t.1,l.1,r.1⟩,r.2)

@[simp] private theorem read_entry (r : Row) (s : Bits) :
    readEntry (entry r s) = (r,s) := by simp [entry,readEntry]

private theorem below {d e : BDD} (r : Reach d e) : sizeOf e ≤ sizeOf d := by
  induction d with
  | leaf => contradiction
  | node v l a s il ir =>
    rcases r with rfl|h|h
    · exact Nat.le_refl _
    · have := il h
      simp; omega
    · have := ir h
      simp; omega

/-- Return the first matching row (or the end position), charging one
table comparison per inspected element. These are comparisons of
abstract nodes or test names, not bit costs of structural equality. -/
def seek {α : Type} [BEq α] (x : α) : List α → Nat × Nat
  | [] => (0,0)
  | a :: as =>
    if a == x then (0,1) else
      let t := seek x as
      (t.1+1,t.2+1)

theorem seek_idx {α : Type} [BEq α] (x : α) (xs : List α) :
    (seek x xs).1 = xs.idxOf x := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    cases h : a == x <;> simp [seek,List.idxOf_cons,h,ih]

theorem seek_cost {α : Type} [BEq α] (x : α) (xs : List α) :
    (seek x xs).2 ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    cases h : a == x <;> simp [seek,h,ih]

structure Visit where
  seen : List BDD
  calls : Nat
  lookups : Nat
  comparisons : Nat

/-- Deterministic left-first depth-first traversal. The table is
accumulated in reverse postorder. A hit skips both child traversals. -/
def visit (seen : List BDD) : BDD → Visit
  | .leaf _ => ⟨seen,1,0,0⟩
  | d@(.node _ l r _) =>
    let p := seek d seen
    if p.1 < seen.length then ⟨seen,1,1,p.2⟩ else
      let a := visit seen l
      let b := visit a.seen r
      ⟨d::b.seen,a.calls+b.calls+1,a.lookups+b.lookups+1,p.2+a.comparisons+b.comparisons⟩

def postorder (d : BDD) := (visit [] d).seen.reverse

private def Complete (xs : List BDD) : Prop :=
  ∀ d ∈ xs, ∀ e, Reach d e → e ∈ xs

private def Ordered (xs : List BDD) : Prop :=
  xs.Pairwise fun a b => ¬ Reach b a

private structure VisitSpec (xs : List BDD) (d : BDD) (v : Visit) : Prop where
  mem : ∀ e, e ∈ v.seen ↔ e ∈ xs ∨ Reach d e
  unique : v.seen.Nodup
  ordered : Ordered v.seen
  calls : v.calls + 2*xs.length = 2*v.seen.length+1
  lookups : v.lookups ≤ v.calls
  cost : v.comparisons ≤ v.calls*v.seen.length

private theorem VisitSpec.closed {xs d v} (s : VisitSpec xs d v) (h : Complete xs) :
    Complete v.seen := by
  intro a m b r
  rw [s.mem] at m ⊢
  exact m.imp (fun old => h a old b r) (fun dep => dep.trans r)

private theorem VisitSpec.larger {xs d v} (s : VisitSpec xs d v) (nd : xs.Nodup) :
    xs.length ≤ v.seen.length :=
  size_le nd fun e m => (s.mem e).mpr (.inl m)

private theorem visit_spec (xs : List BDD) (d : BDD)
    (h : Complete xs) (nd : xs.Nodup) (ord : Ordered xs) :
    VisitSpec xs d (visit xs d) := by
  induction d generalizing xs with
  | leaf b =>
    exact ⟨fun e => by simp [visit,Reach],nd,ord,by simp [visit];omega,Nat.zero_le _,Nat.zero_le _⟩
  | node v l r stamp il ir =>
    let d := BDD.node v l r stamp
    have cost := seek_cost d xs
    rw [visit]
    dsimp only
    split
    · rename_i test
      have hit : d ∈ xs := List.idxOf_lt_length_iff.mp (by rw [← seek_idx];exact test)
      refine ⟨fun e => ⟨Or.inl,fun u => u.elim id (h d hit e)⟩,nd,ord,?_,Nat.le_refl _,?_⟩
      · simp;omega
      simpa only [Nat.one_mul] using cost
    rename_i miss
    have fresh : d ∉ xs := fun m => miss (by rw [seek_idx];exact List.idxOf_lt_length_iff.mpr m)
    have a := il xs h nd ord
    have b := ir _ (a.closed h) a.unique a.ordered
    have new : d ∉ (visit (visit xs l).seen r).seen := by
      rw [b.mem,a.mem]
      rintro ((old|left)|right)
      · exact fresh old
      · have := below left; simp [d] at this;omega
      · have := below right; simp [d] at this;omega
    refine ⟨?_,List.nodup_cons.mpr ⟨new,b.unique⟩,
      List.pairwise_cons.mpr ⟨?_,b.ordered⟩,?_,?_,?_⟩
    · intro e
      simp only [List.mem_cons,b.mem,a.mem,Reach]
      grind
    · exact fun e m r => new (b.closed (a.closed h) _ m _ r)
    · have := a.calls
      have := b.calls
      simp only [List.length_cons]
      omega
    · exact Nat.add_le_add_right (Nat.add_le_add a.lookups b.lookups) 1
    · have x := a.larger nd
      have y := b.larger a.unique
      have left := Nat.le_trans a.cost (Nat.mul_le_mul_left _ y)
      have right := b.cost
      unfold d at cost
      simp only [List.length_cons,Nat.mul_succ,Nat.add_mul,Nat.one_mul]
      omega

private theorem empty_visit (d : BDD) : VisitSpec [] d (visit [] d) :=
  visit_spec [] d (by simp [Complete]) .nil .nil

theorem mem_postorder {d e : BDD} : e ∈ postorder d ↔ Reach d e := by
  simp [postorder,(empty_visit d).mem]

theorem postorder_nodup (d : BDD) : (postorder d).Nodup :=
  List.pairwise_reverse.mpr ((empty_visit d).unique.imp (fun h => Ne.symm h))

theorem postorder_ordered (d : BDD) :
    (postorder d).Pairwise (fun a b => ¬ Reach a b) :=
  List.pairwise_reverse.mpr (empty_visit d).ordered

theorem postorder_length (d : BDD) : (postorder d).length = count [d] := by
  rw [← nodes_length]
  have same (e : BDD) : e ∈ postorder d ↔ e ∈ nodes [d] := by simp [mem_postorder,mem_nodes]
  exact Nat.le_antisymm (size_le (postorder_nodup d) fun e => (same e).mp)
    (size_le (nodes_nodup _) fun e => (same e).mpr)

theorem visit_calls (d : BDD) : (visit [] d).calls = 2*count [d]+1 := by
  rw [← postorder_length,postorder,List.length_reverse]
  simpa using (empty_visit d).calls

theorem visit_lookups (d : BDD) : (visit [] d).lookups ≤ 2*count [d]+1 :=
  Nat.le_trans (empty_visit d).lookups (Nat.le_of_eq (visit_calls d))

theorem visit_comparisons (d : BDD) :
    (visit [] d).comparisons ≤ (2*count [d]+1)*count [d] := by
  have h := (empty_visit d).cost
  rw [visit_calls] at h
  rw [← postorder_length,postorder,List.length_reverse] at h ⊢
  exact h

/-- Child IDs zero and one name the terminals. -/
def ref (pool : List BDD) : BDD → Nat
  | .leaf false => 0
  | .leaf true => 1
  | d@(.node ..) => (seek d pool).1 + 2

private theorem order_index {xs : List BDD} {parent child : BDD}
    (ord : xs.Pairwise fun a b => ¬ Reach a b) (mp : parent ∈ xs) (mc : child ∈ xs)
    (reach : Reach parent child) (ne : parent ≠ child) :
    xs.idxOf child < xs.idxOf parent := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨first,rest⟩ := List.pairwise_cons.mp ord
    have np : x ≠ parent := by
      rintro rfl
      exact first child ((List.mem_cons.mp mc).resolve_left (Ne.symm ne)) reach
    have tp := (List.mem_cons.mp mp).resolve_left (Ne.symm np)
    by_cases e : x = child
    · subst x
      simp [List.idxOf_cons,show (child == parent) = false by simp [np]]
    have tc := (List.mem_cons.mp mc).resolve_left (Ne.symm e)
    simpa [List.idxOf_cons,show (x == parent) = false by simp [np],
      show (x == child) = false by simp [e]] using ih rest tp tc

/-- Every child reference points strictly backwards in the emitted DAG.
IDs zero and one are the two terminals. -/
theorem backward {d : BDD} {v l r s} (m : Reach d (.node v l r s))
    (child : BDD) (side : child = l ∨ child = r) :
    ref (postorder d) child < ref (postorder d) (.node v l r s) := by
  have ne : BDD.node v l r s ≠ child := by
    intro e
    have size := congrArg sizeOf e
    rcases side with rfl | rfl <;> simp at size <;> omega
  cases child with
  | leaf b => cases b <;> simp [ref] <;> omega
  | node u a b t =>
    have rch : Reach (.node v l r s) (.node u a b t) := by
      rcases side with rfl | rfl
      · exact .inr (.inl (.inl rfl))
      · exact .inr (.inr (.inl rfl))
    rw [ref,ref,seek_idx,seek_idx]
    exact Nat.add_lt_add_right (order_index (postorder_ordered d) (mem_postorder.mpr m)
      (mem_postorder.mpr (m.trans rch)) rch ne) _

def describe (xs : List Var) (pool : List BDD) : BDD → Row
  | .leaf _ => ⟨0,0,0⟩
  | .node v l r _ => ⟨(seek v xs).1,ref pool l,ref pool r⟩

structure Wire where
  tests : List Var
  bound : Nat
  root : Nat
  rows : List Row
  deriving Repr

def share (q : PolyQuery) : Wire :=
  let pool := postorder q.root
  ⟨q.tests,q.bound,ref pool q.root,pool.map (describe q.tests pool)⟩

/-- Instrument the same seek operations used to emit child references.
A terminal needs no table lookup. -/
def indexedRef (pool : List BDD) : BDD → Nat × Nat
  | .leaf false => (0,0)
  | .leaf true => (1,0)
  | d@(.node ..) =>
    let t := seek d pool
    (t.1+2,t.2)

theorem indexedRef_eq (pool : List BDD) (d : BDD) :
    (indexedRef pool d).1 = ref pool d ∧ (indexedRef pool d).2 ≤ pool.length := by
  cases d with
  | leaf b => cases b <;> simp [indexedRef,ref]
  | node v l r s => exact ⟨rfl,seek_cost _ _⟩

def indexedRow (xs : List Var) (pool : List BDD) : BDD → Row × Nat
  | .leaf _ => (⟨0,0,0⟩,0)
  | .node v l r _ =>
    let t := seek v xs
    let lo := indexedRef pool l
    let hi := indexedRef pool r
    (⟨t.1,lo.1,hi.1⟩,t.2+lo.2+hi.2)

theorem indexedRow_eq (xs : List Var) (pool : List BDD) (d : BDD) :
    (indexedRow xs pool d).1 = describe xs pool d ∧
    (indexedRow xs pool d).2 ≤ xs.length + 2*pool.length := by
  cases d with
  | leaf b => exact ⟨rfl,Nat.zero_le _⟩
  | node v l r s =>
    obtain ⟨a,lo⟩ := indexedRef_eq pool l
    obtain ⟨b,hi⟩ := indexedRef_eq pool r
    have test := seek_cost v xs
    simp only [indexedRow,describe,a,b,true_and]
    omega

private theorem indexed_sum (xs : List Var) (pool ds : List BDD) :
    ((ds.map (indexedRow xs pool)).map Prod.snd).sum ≤ (xs.length+2*pool.length)*ds.length := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add ih (indexedRow_eq xs pool d).2

/-- Costed encoder. One depth-first traversal, one root reference
and at most three linear searches per row. -/
def indexed (q : PolyQuery) : Wire × Nat :=
  let seen := visit [] q.root
  let pool := seen.seen.reverse
  let root := indexedRef pool q.root
  let rows := pool.map (indexedRow q.tests pool)
  (⟨q.tests,q.bound,root.1,rows.map Prod.fst⟩,
    seen.comparisons + root.2 + (rows.map Prod.snd).sum)

theorem indexed_eq (q : PolyQuery) : (indexed q).1 = share q := by
  let pool := postorder q.root
  have eq : ((pool.map (indexedRow q.tests pool)).map Prod.fst) =
      pool.map (describe q.tests pool) := by
    rw [List.map_map]
    exact List.map_congr_left (fun d _ => (indexedRow_eq q.tests pool d).1)
  change Wire.mk q.tests q.bound (indexedRef pool q.root).1
    ((pool.map (indexedRow q.tests pool)).map Prod.fst) =
    Wire.mk q.tests q.bound (ref pool q.root) (pool.map (describe q.tests pool))
  rw [eq,(indexedRef_eq pool q.root).1]

/-- An explicit polynomial in the number of tests and distinct nodes.
This counts comparisons, not the time for comparing arbitrary BDD trees. -/
theorem indexed_comparisons (q : PolyQuery) :
    (indexed q).2 ≤ (q.tests.length+4*count [q.root]+2)*count [q.root] := by
  let pool := postorder q.root
  have a := visit_comparisons q.root
  have b := (indexedRef_eq pool q.root).2
  have c := indexed_sum q.tests pool pool
  change (visit [] q.root).comparisons + (indexedRef pool q.root).2 +
    ((pool.map (indexedRow q.tests pool)).map Prod.snd).sum ≤ _
  have len : pool.length = count [q.root] := postorder_length _
  rw [len] at b c
  simp only [Nat.add_mul,Nat.one_mul,Nat.mul_assoc] at a c ⊢
  omega

def serialize (w : Wire) : Bits :=
  table name w.tests (num w.bound (num w.root (table entry w.rows [])))

def parse (s : Bits) : Wire :=
  let ts := readTable readName s
  let b := readNum ts.2
  let r := readNum b.2
  ⟨ts.1,b.1,r.1,(readTable readEntry r.2).1⟩

theorem parse_serialize (w : Wire) : parse (serialize w) = w := by
  simp [serialize,parse,read_table read_name,read_table read_entry]

def query : PolyEncoding := fun q => serialize (share q)

theorem row_count (q : PolyQuery) : (share q).rows.length = count [q.root] := by
  rw [share,List.length_map,postorder_length]

private def look (ds : List BDD) : Nat → BDD
  | 0 => .leaf false
  | 1 => .leaf true
  | i+2 => ds[i]?.getD (.leaf false)

private def build (xs : List Var) (ds : List BDD) (e : Row) : BDD :=
  let v := xs[e.test]?.getD (0,none)
  let l := look ds e.lo
  let r := look ds e.hi
  .node v l r (nodeHash v l r)

/-- Parallel rounds reconstruct the graph in any row order. Each pass
reuses references from the previous pass. -/
def expand (w : Wire) : Nat → List BDD
  | 0 => []
  | n+1 => w.rows.map (build w.tests (expand w n))

def decode (s : Bits) : BDD × List Var × Nat :=
  let w := parse s
  (look (expand w w.rows.length) w.root,w.tests,w.bound)

private theorem fetch {α : Type} [BEq α] [LawfulBEq α] {x : α} {xs : List α}
    (m : x ∈ xs) : xs[xs.idxOf x]? = some x := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    by_cases eq : y = x
    · subst y; simp
    · have tail := (List.mem_cons.mp m).resolve_left (Ne.symm eq)
      simpa [List.idxOf_cons,show (y == x) = false from by simp [eq]] using ih tail

private theorem smaller {v l r s d} (side : d = l ∨ d = r) :
    count [d] < count [.node v l r s] := by
  rw [← nodes_length,← nodes_length]
  let parent := BDD.node v l r s
  have ne : parent ∉ nodes [d] := by
    intro m
    obtain ⟨_,h,child⟩ := mem_nodes.mp m
    obtain rfl := List.mem_singleton.mp h
    have le := below child
    rcases side with rfl|rfl <;> simp [parent] at le <;> omega
  change (parent :: nodes [d]).length ≤ (nodes [parent]).length
  apply size_le (List.nodup_cons.mpr ⟨ne,nodes_nodup _⟩)
  intro e m
  refine mem_nodes.mpr ⟨_,List.mem_cons_self,?_⟩
  rcases List.mem_cons.mp m with rfl|h
  · exact .inl rfl
  obtain ⟨_,hd,child⟩ := mem_nodes.mp h
  obtain rfl := List.mem_singleton.mp hd
  rcases side with rfl|rfl
  · exact .inr (.inl child)
  · exact .inr (.inr child)

private theorem restore (q : PolyQuery) (d : BDD)
    (rd : Reduced d) (conn : ∀ e, Reach d e → Reach q.root e)
    (support : ∀ v, Depends d v → v ∈ q.tests) (n : Nat) (enough : count [d] ≤ n) :
    look (expand (share q) n) (ref (postorder q.root) d) = d := by
  induction d generalizing n with
  | leaf b => cases b <;> rfl
  | node v l r s il ir =>
    have sm : count [l] < count [.node v l r s] := smaller (.inl rfl)
    cases n with
    | zero => omega
    | succ n =>
      have sr : count [r] < count [.node v l r s] := smaller (.inr rfl)
      have dl := depends_node rd
      have ml := support v ((dl v).mpr (.inl rfl))
      have md : BDD.node v l r s ∈ postorder q.root :=
        mem_postorder.mpr (conn _ (.inl rfl))
      obtain ⟨stamp,_,_,_,rl,rr⟩ := rd
      have keepL := il rl (fun _ h => conn _ (.inr (.inl h)))
        (fun w h => support w ((dl w).mpr (.inr (.inl h)))) n (by omega)
      have keepR := ir rr (fun _ h => conn _ (.inr (.inr h)))
        (fun w h => support w ((dl w).mpr (.inr (.inr h)))) n (by omega)
      rw [ref,seek_idx,look,expand,show (share q).rows = (postorder q.root).map
        (describe q.tests (postorder q.root)) by rfl,List.getElem?_map,List.getElem?_map,fetch md]
      simp only [Option.map_some,Option.getD_some]
      simp only [build,describe,seek_idx,show (share q).tests = q.tests by rfl,fetch ml,Option.getD_some,
        keepL,keepR]
      rw [stamp]

theorem roundtrip (q : PolyQuery) : decode (query q) = (q.root,q.tests,q.bound) := by
  simp only [query,decode,parse_serialize,row_count]
  have supp : ∀ v, Depends q.root v → v ∈ q.tests :=
    fun v d => (q.live.support v).mpr ⟨_,List.mem_cons_self,d⟩
  exact congrArg (fun d => (d,q.tests,q.bound))
    (restore q q.root (q.live.red _ List.mem_cons_self) (fun _ h => h) supp _ (Nat.le_refl _))

theorem injective {p q : PolyQuery} (h : query p = query q) : p = q := by
  have h' := congrArg decode h
  rw [roundtrip,roundtrip] at h'
  obtain ⟨roots,tests,bounds⟩ := Prod.mk.inj h' |>.imp_right Prod.mk.inj
  cases p
  cases q
  simp only at roots tests bounds
  subst_vars
  rfl

/-- The output permutation uses one index per test, in returned order. -/
def order : PolyOrderEncoding := fun q ys => table num (ys.map q.tests.idxOf) []

def decodeOrder (q : PolyQuery) (s : Bits) : List Var :=
  (readTable readNum s).1.map fun i => q.tests[i]?.getD (0,none)

theorem order_roundtrip (q : PolyQuery) (ys : List Var) (p : ys.Perm q.tests) :
    decodeOrder q (order q ys) = ys := by
  simp only [decodeOrder,order,read_table read_num,List.map_map]
  refine Eq.trans ((List.map_inj_left (g := id)).mpr ?_) (List.map_id ys)
  intro v h
  simp [fetch (p.subset h)]

theorem order_size (q : PolyQuery) (ys : List Var) (p : ys.Perm q.tests) :
    (order q ys).length ≤ (q.tests.length + 2)*q.tests.length + 1 := by
  unfold order
  have size := table_size (put := num) (xs := ys.map q.tests.idxOf)
    (q.tests.length + 1) [] (by
      intro i h s
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp h
      rw [num_length]
      exact Nat.add_le_add_right (Nat.succ_le_succ List.idxOf_le_length) _)
  simpa only [List.length_map,List.length_nil,Nat.add_zero,p.length_eq] using size

/-- A dense renaming assigns each test a slot below n, with a missing
arc or an arc whose origin is also below n. -/
def Dense (q : PolyQuery) : Prop :=
  ∀ v ∈ q.tests, v.1 < q.tests.length ∧ ∀ a ∈ v.2, a.1 < q.tests.length

private theorem pointer_size (pool : List BDD) (d : BDD) : ref pool d ≤ pool.length + 2 := by
  cases d with
  | leaf b => cases b <;> simp [ref]
  | node v l r s => rw [ref,seek_idx]; exact Nat.add_le_add_right List.idxOf_le_length 2

private theorem row_size (xs : List Var) (pool : List BDD) (d : BDD) (s : Bits) :
    (entry (describe xs pool d) s).length ≤ xs.length + 2*pool.length + 7 + s.length := by
  cases d with
  | leaf b => simp [entry,describe]; omega
  | node v l r stamp =>
    have left := pointer_size pool l
    have right := pointer_size pool r
    have test := (List.idxOf_le_length (l := xs) (a := v))
    simp only [entry,describe,seek_idx,num_length]
    omega

def sizeBound (n m : Nat) : Nat :=
  (2*n+5)*n + (n+2*m+8)*m + 2*m + 6

theorem query_size (q : PolyQuery) (dense : Dense q) :
    (query q).length ≤ sizeBound q.tests.length (count [q.root]) := by
  let n := q.tests.length
  let pool := postorder q.root
  let rows := pool.map (describe q.tests pool)
  let body := table entry rows []
  have header (v) (h : v ∈ q.tests) (s : Bits) : (name v s).length ≤ 2*n+4+s.length := by
    obtain ⟨slot,arc⟩ := dense v h
    rcases v with ⟨i,_|⟨j,b⟩⟩
    · simp only [name,num_length,List.length_cons]; unfold n; simp only at slot; omega
    · have idx := arc (j,b) rfl
      simp only [name,num_length,List.length_cons]
      unfold n
      simp only at slot idx
      omega
  let tail := num q.bound (num (ref pool q.root) body)
  have outer := table_size (put := name) (2*n+4) tail header
  have inner := table_size (put := entry) (xs := rows) (n + 2*pool.length+7) [] (by
    intro e h
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp h
    exact row_size q.tests pool d)
  have cap : q.bound ≤ pool.length := by simpa [pool,postorder_length] using q.cap
  have ptr := pointer_size pool q.root
  change body.length ≤ (n + 2*pool.length+8) * rows.length + 1 + 0 at inner
  rw [show rows.length = pool.length from List.length_map _] at inner
  apply Nat.le_trans outer
  rw [show count [q.root] = pool.length from (postorder_length _).symm]
  unfold tail sizeBound
  rw [num_length,num_length]
  change (2*n+5)*n + 1 + _ ≤ (2*n+5)*n + (n+2*pool.length+8)*pool.length + 2*pool.length + 6
  omega

theorem size_mono {n m n' m' : Nat} (hn : n ≤ n') (hm : m ≤ m') :
    sizeBound n m ≤ sizeBound n' m' := by
  have a := Nat.mul_le_mul_left 2 hn
  have b := Nat.mul_le_mul_left 2 hm
  exact Nat.add_le_add_right (Nat.add_le_add
    (Nat.add_le_add (Nat.mul_le_mul (by omega) hn)
      (Nat.mul_le_mul (by omega) hm)) b) 6

theorem compact_size (q : PolyQuery) {degree : Nat} (dense : Dense q)
    (compact : q.Compact degree) :
    (query q).length ≤ sizeBound q.tests.length ((q.tests.length + 2)^degree) :=
  Nat.le_trans (query_size q dense) (size_mono (Nat.le_refl _) compact)

#print axioms mem_postorder
#print axioms postorder_ordered
#print axioms postorder_nodup
#print axioms backward
#print axioms visit_lookups
#print axioms indexed_comparisons
#print axioms indexed_eq
#print axioms row_count
#print axioms roundtrip
#print axioms injective
#print axioms order_roundtrip
#print axioms order_size
#print axioms compact_size
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.SelectBits
