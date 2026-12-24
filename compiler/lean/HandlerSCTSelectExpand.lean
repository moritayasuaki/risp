import HandlerSCTSelectStages
import HandlerSCTSelectTree

/-!
Build the selector expansion bottom up. The subset enumeration splits into
adjacent pairs at the last unprocessed variable. A scan from right to left
remembers the high child while waiting for the low child. Each pair contributes
at most the size of its two children and one decision to the next list.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Machine
open SingleTime Bellman

variable {I : Type} {x : I → Bits} {pre : I → List Var}
  {v : I → Var} {l r : I → BDD} {ds : I → List BDD}

namespace Expansion

/-- Stamps are deliberately absent from the wire format. Structural
comparison is sufficient for the reduced subtrees in the expansion. -/
def combine (v : Var) (l r : BDD) :=
  if bits l == bits r then l else .node v l r (nodeHash v l r)

theorem combine_eq (v : Var) {l r : BDD} (hl : Reduced l) (hr : Reduced r) :
    combine v l r = ROBDD.mk v l r := by
  have eq : bits l == bits r ↔ l = r :=
    (beq_iff_eq).trans ⟨tree_inj hl hr,congrArg bits⟩
  simp [combine,ROBDD.mk,eq]

theorem combine_size (v : Var) (l r : BDD) :
    (bits (combine v l r)).length ≤ (bits l).length + (bits r).length +
      (4*(bits v).length + 9) := by
  unfold combine
  split
  · omega
  rw [bits_node]
  exact Nat.le_refl _

theorem combine_run (a : Build x v) (b : Build x l) (c : Build x r) :
    Build x (fun i => combine (v i) (l i) (r i)) :=
  (b.compare c).cond b (a.node b c)

abbrev Pending := Option BDD × List BDD

def push (v : Var) (p : Pending) (l : BDD) : Pending :=
  match p.1 with
  | none => (some l,p.2)
  | some r => (none,combine v l r :: p.2)

def scan (v : Var) (ds : List BDD) : Pending :=
  ds.reverse.foldl (push v) (none,[])

def pass (ds : List BDD) (v : Var) := (scan v ds).2

private theorem some_length (d : BDD) : (bits (some d)).length = (bits d).length + 1 := rfl

private theorem push_cost (v : Var) (p : Pending) (d : BDD) :
    (bits (push v p d)).length ≤ (bits p).length + (2*(bits d).length + (8*(bits v).length + 20)) := by
  obtain ⟨_|r,tail⟩ := p
  · simp only [push,bits_pair,frame_length,some_length]
    omega
  have lim := combine_size v d r
  simp only [push,bits_pair,frame_length,bits_cons,some_length,
    show (bits (none : Option BDD)).length = 0 from rfl]
  omega

theorem scan_cons (v : Var) (d : BDD) (ds : List BDD) :
    scan v (d::ds) = push v (scan v ds) d := by
  rw [scan,List.reverse_cons,List.foldl_append,List.foldl_cons,List.foldl_nil]
  rfl

theorem pass_cost (v : Var) (ds : List BDD) :
    (pass ds v).length ≤ ds.length ∧
    (bits (pass ds v)).length ≤ (bits ds).length + (8*(bits v).length + 20)*ds.length := by
  have lim : (scan v ds).2.length ≤ ds.length ∧
      (bits (scan v ds)).length ≤ (bits ds).length + (8*(bits v).length + 20)*ds.length + 1 := by
    induction ds with
    | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
    | cons d ds ih =>
      have step := push_cost v (scan v ds) d
      rw [scan_cons,List.length_cons,bits_cons,frame_length,Nat.mul_succ]
      constructor
      · have len := ih.1
        cases h : scan v ds with
        | mk o tail =>
          rw [h] at len
          cases o <;> simp only [push,List.length_cons] at len ⊢ <;> omega
      omega
  refine ⟨lim.1,?_⟩
  have e := lim.2
  unfold pass
  cases h : scan v ds with
  | mk o tail =>
    rw [h,bits_pair,frame_length] at e
    exact Nat.le_of_add_le_add_left (by omega : 1+(bits tail).length ≤ _)

private theorem push_run {p : I → Pending} (a : Build x v) (b : Build x p) (c : Build x l) :
    Build x (fun i => push (v i) (p i) (l i)) := by
  have node := combine_run a c (b.fst.getD (Build.const x (.leaf false)))
  have full := (Build.const x (none : Option BDD)).pair (node.cons b.snd)
  refine (b.fst.isSome.cond full (c.some.pair b.snd)).eq ?_
  intro i
  unfold push
  cases (p i).1 <;> rfl

theorem pass_run (a : Build x ds) (b : Build x v) :
    Build x (fun i => pass (ds i) (v i)) := by
  let op := fun i => push (v i)
  have start := Build.const x ((none,[]) : Pending)
  have fee := ((Small.const x 2).mul a.size).add
    (((Small.const x 8).mul b.size).add (Small.const x 20))
  have lim := accum a.reverse start op fee (by
    intro i p d m
    have le := bits_mem (List.mem_reverse.mp m)
    exact Nat.le_trans (push_cost (v i) p d)
      (Nat.add_le_add_left (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.le_of_lt le)) _) _))
  refine (a.reverse.foldl start op ?_ lim).snd
  have u := Build.extra (y := fun j : (I × Pending) × BDD => x j.1.1)
    (Build.read fun j => (j.1.2,j.2))
  have var := (b.reindex (fun j : (I × Pending) × BDD => j.1.1)).keep
    (fun j => bits (j.1.2,j.2))
  exact push_run var u.fst u.snd

/-- Every live intermediate list is charged to the source rows and the
original variable list. In particular the accumulator bound does not
iterate a polynomial bound once per level. -/
private theorem rows_cost (vs : List Var) (rows : List BDD) (cap : Nat)
    (h : ∀ v ∈ vs, (bits v).length ≤ cap) :
    (bits (vs.foldl pass rows)).length ≤
      (bits rows).length + (8*cap+20)*rows.length*vs.length := by
  induction vs generalizing rows with
  | nil => simp
  | cons v vs ih =>
    have row := pass_cost v rows
    have add := Nat.mul_le_mul_right rows.length
      (Nat.add_le_add_right (Nat.mul_le_mul_left 8 (h v List.mem_cons_self)) 20)
    have le := Nat.mul_le_mul_right vs.length
      (Nat.mul_le_mul_left (8*cap+20) row.1)
    have rest := ih (pass rows v) (fun u hu => h u (List.mem_cons_of_mem _ hu))
    rw [List.foldl_cons,List.length_cons,Nat.mul_succ]
    omega

theorem rows_run (a : Build x pre) (b : Build x ds) :
    Build x (fun i => (pre i).reverse.foldl pass (ds i)) := by
  have lim := ((Small.const x 8).mul a.size).add (Small.const x 20)
  obtain ⟨p,bound⟩ := b.size.add ((lim.mul b.size).mul a.size)
  refine a.reverse.foldl b (fun _ => pass) ?_ ?_
  · have u := Build.extra (y := fun j : (I × List BDD) × Var => x j.1.1)
      (Build.read fun j => (j.1.2,j.2))
    exact pass_run u.fst u.snd
  refine ⟨p,fun i u v h => ?_⟩
  change (pre i).reverse = u ++ v at h
  have sub : u ⊆ pre i := fun _ m =>
    List.mem_reverse.mp (h.symm ▸ List.mem_append_left v m)
  have size : u.length ≤ (bits (pre i)).length := by
    have le := congrArg List.length h
    rw [List.length_reverse,List.length_append] at le
    have := length_le (pre i)
    omega
  have full := rows_cost u (ds i) (bits (pre i)).length
    (fun _ m => Nat.le_of_lt (bits_mem (sub m)))
  exact Nat.le_trans full (Nat.le_trans
    (Nat.add_le_add_left (Nat.mul_le_mul (Nat.mul_le_mul_left _ (length_le _)) size) _)
    (bound i))

def splitKeys (v : Var) (t : List Var) := [t,t++[v]]

theorem keys_split (v : Var) (pre : List Var) :
    keys (pre++[v]) = (keys pre).flatMap (splitKeys v) := by
  induction pre with
  | nil => rfl
  | cons u pre ih =>
    rw [List.cons_append,keys,ih,keys,List.flatMap_append]
    congr 1
    induction keys pre with
    | nil => rfl
    | cons t ts rest =>
      simp only [List.flatMap_cons,List.map_cons,List.map_append,rest]
      rfl

def onKey (t : List Var) : Env := fun v => t.contains v

private theorem off (v : Var) (t : List Var) (m : v ∉ t) :
    assign (onKey t) v false = onKey t := by
  funext w
  by_cases e : w = v <;> simp [assign,onKey,e,m]

private theorem on (v : Var) (t : List Var) :
    assign (onKey t) v true = onKey (t++[v]) := by
  funext w
  by_cases e : w = v <;> simp [assign,onKey,e]

def row (term : Env → BDD) (tail t : List Var) :=
  Bank.expand term tail (onKey t)

def layerFor (term : Env → BDD) (pre tail : List Var) :=
  (keys pre).map (row term tail)

private theorem pair (term : Env → BDD) (tail t : List Var) (v : Var) (fresh : v ∉ t)
    (red : ∀ a, Reduced (Bank.expand term tail a)) :
    combine v (row term tail t) (row term tail (t++[v])) = row term (v::tail) t := by
  unfold row
  rw [combine_eq v (red _) (red _)]
  rw [Bank.expand,off v t fresh,on]

private theorem pairs (term : Env → BDD) (tail : List Var) (v : Var) (ts : List (List Var))
    (fresh : ∀ t ∈ ts, v ∉ t) (red : ∀ a, Reduced (Bank.expand term tail a)) :
    scan v ((ts.flatMap (splitKeys v)).map (row term tail)) =
      (none,ts.map (row term (v::tail))) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [List.flatMap_cons,splitKeys,List.cons_append,List.cons_append,List.nil_append,
      List.map_cons,List.map_cons,scan_cons,scan_cons,ih (fun a m => fresh a (List.mem_cons_of_mem _ m))]
    simp only [push,List.map_cons,pair term tail t v (fresh t List.mem_cons_self) red]

theorem pass_eq (term : Env → BDD) (pre tail : List Var) (v : Var)
    (fresh : v ∉ pre) (red : ∀ a, Reduced (Bank.expand term tail a)) :
    pass (layerFor term (pre++[v]) tail) v = layerFor term pre (v::tail) := by
  have skip (t) (m : t ∈ keys pre) : v ∉ t := fun mv => fresh ((keys_sub m).subset mv)
  rw [pass,layerFor,keys_split,pairs term tail v (keys pre) skip red]
  rfl

theorem rows_eq (term : Env → BDD) (pre tail : List Var)
    (nd : (pre++tail).Nodup) (sorted : tail.Pairwise Before)
    (red : ∀ a, Reduced (term a)) (late : ∀ v ∈ tail, ∀ a, After v (term a)) :
    tail.reverse.foldl pass (layerFor term (pre++tail) []) = layerFor term pre tail := by
  induction tail generalizing pre with
  | nil => simp
  | cons v vs ih =>
    have m : v ∉ pre := fun mv => (List.nodup_append.mp nd).2.2 v mv v List.mem_cons_self rfl
    have st := (List.pairwise_cons.mp sorted).2
    have rest (w) (mw : w ∈ vs) := late w (List.mem_cons_of_mem _ mw)
    have rt (a) := (Bank.expand_reduced term red st rest a).1
    have perm : pre ++ v :: vs = (pre++[v])++vs := by simp
    rw [List.reverse_cons,List.foldl_append,perm,ih _ (perm ▸ nd) st rest,List.foldl_cons,
      List.foldl_nil,pass_eq term pre vs v m rt]

theorem expand_eq (term : Env → BDD) (pre : List Var)
    (sorted : pre.Pairwise Before) (red : ∀ a, Reduced (term a))
    (late : ∀ v ∈ pre, ∀ a, After v (term a)) :
    pre.reverse.foldl pass ((keys pre).map (fun t => term (onKey t))) =
      [Bank.expand term pre (fun _ => false)] := by
  have nd : pre.Nodup := sorted.imp (fun lt e => by subst_vars; exact lt.asymm lt)
  exact rows_eq term [] pre nd sorted red late

end Expansion

/-- For each subset of the prefix, the supplied program builds the
terminal at its characteristic assignment. The fixed program then
assembles exactly the expansion in the original storage order. -/
theorem Build.expandTree {terminal : I → Env → BDD}
    (a : Build x pre) (cap : Small x (fun i => 2^(pre i).length))
    (sorted : ∀ i, (pre i).Pairwise Before)
    (red : ∀ i u, Reduced (terminal i u))
    (late : ∀ i v, v ∈ pre i → ∀ u, After v (terminal i u))
    (term : Mapper x (fun i => Bellman.keys (pre i))
      (fun i t => terminal i (fun v => t.contains v))) :
    Build x (fun i => Bank.expand (terminal i) (pre i) (fun _ => false)) := by
  have initial := (a.keys cap).mapEach
    (g := fun i t => terminal i (Expansion.onKey t)) term
  have full := Expansion.rows_run a initial
  refine (full.hd (BDD.leaf false)).eq ?_
  intro i
  rw [Expansion.expand_eq (terminal i) (pre i) (sorted i) (red i) (late i)]
  rfl

#print axioms Build.expandTree
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Machine
