import HandlerSCTSelectBellman
import HandlerSCTSelectSeed
import HandlerSCTSelectLookup

/-!
Compilation of the selector optimizer to the bit-stack machine. First
tabulate a charge for every subset and variable. Then stream the levels
of the Bellman recurrence. The loop invariant bounds the wire size of
each intermediate row, including keys, orders and unary scores.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Machine
open SingleTime DP Bellman

instance : Wire Choice := ⟨fun c => bits (c.order,c.cost)⟩

@[simp] theorem bits_choice (c : Choice) :
    (bits c).length = 2*(bits c.order).length + 1 + c.cost := by
  change (bits (c.order,c.cost)).length = _
  simp

theorem Build.choice {I : Type} {x : I → Bits} {xs : I → List Var} {n : I → Nat}
    (a : Build x xs) (b : Build x n) : Build x (fun i => Choice.mk (xs i) (n i)) := a.pair b

theorem Build.orderOf {I : Type} {x : I → Bits} {c : I → Choice}
    (h : Build x c) : Build x (fun i => (c i).order) :=
  (show Build x (fun i => ((c i).order,(c i).cost)) from h).fst

theorem Build.costOf {I : Type} {x : I → Bits} {c : I → Choice}
    (h : Build x c) : Build x (fun i => (c i).cost) :=
  (show Build x (fun i => ((c i).order,(c i).cost)) from h).snd

namespace Stages

abbrev Fees := List ((List Var × Var) × Nat)

def prepare (fee : Fee) (vars : List Var) : Fees :=
  (keys vars).flatMap fun xs => vars.map fun v => ((xs,v),fee xs v)

def readFee (fees : Fees) (xs : List Var) (v : Var) := (fees.lookup (xs,v)).getD 0

variable {fee : Fee} {vars xs : List Var} {v : Var}

private theorem lookup_found {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)}
    {a : α} {b : β} (m : (a,b) ∈ l) (single : ∀ d, (a,d) ∈ l → d = b) :
    l.lookup a = some b := by
  induction l with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨k,c⟩ := p
    rw [List.lookup_cons]
    by_cases e : a = k
    · subst k
      simp [single c List.mem_cons_self]
    have no := Bool.eq_false_iff.mpr (fun yes : (a == k) = true => e (beq_iff_eq.mp yes))
    rw [no]
    exact ih ((List.mem_cons.mp m).resolve_left (fun h => e (Prod.mk.inj h).1))
      (fun d t => single d (List.mem_cons_of_mem _ t))

theorem read_prepare (fee : Fee) (sub : xs.Sublist vars) (m : v ∈ xs) :
    readFee (prepare fee vars) xs v = fee xs v := by
  suffices (prepare fee vars).lookup (xs,v) = some (fee xs v) by rw [readFee,this]; rfl
  apply lookup_found
  · exact List.mem_flatMap.mpr ⟨xs,keys_mem sub,List.mem_map.mpr ⟨v,sub.subset m,rfl⟩⟩
  intro d md
  obtain ⟨ys,_,t⟩ := List.mem_flatMap.mp md
  obtain ⟨w,_,eq⟩ := List.mem_map.mp t
  cases eq
  rfl

private theorem natural_prepare (fee : Fee) (sub : xs.Sublist vars) :
    natural (readFee (prepare fee vars)) xs = natural fee xs := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    rw [natural,natural,read_prepare fee sub List.mem_cons_self,
      ih ((List.Sublist.refl vs).cons v |>.trans sub)]

private theorem sweep_eq {a b : Var → Choice} (c : Choice)
    (e : ∀ v ∈ xs, a v = b v) : sweep a xs c = sweep b xs c := by
  induction xs generalizing c with
  | nil => rfl
  | cons v vs ih =>
    rw [sweep,sweep,e v List.mem_cons_self]
    exact ih _ (fun _ m => e _ (List.mem_cons_of_mem _ m))

theorem entry_prepare (fee : Fee) (sub : xs.Sublist vars) {n : Nat} (len : xs.length = n) :
    entry (readFee (prepare fee vars)) vars xs = entry fee vars xs := by
  induction n generalizing xs with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp len
    rfl
  | succ n ih =>
    rw [entry_eq _ sub len,entry_eq fee sub len,Bellman.pick,Bellman.pick,natural_prepare fee sub]
    apply sweep_eq
    intro v m
    have less : (xs.erase v).length = n := by rw [List.length_erase_of_mem m,len]; rfl
    have e := ih (List.erase_sublist.trans sub) less
    rw [entry,entry,less] at e
    rw [alternative,alternative]
    simp only [e,read_prepare fee sub m]

def fromFees (fees : Fees) (vars : List Var) := entry (readFee fees) vars vars

theorem fromFees_eq (fs : List Fn) (vars : List Var) :
    fromFees (prepare (charge fs vars) vars) vars = Bellman.solve fs vars :=
  entry_prepare _ (.refl _) rfl


private theorem lookup_mem {α β : Type} [BEq α] [LawfulBEq α] {l : List (α × β)}
    {a : α} {b : β} (m : l.lookup a = some b) : (a,b) ∈ l := by
  induction l with
  | nil => contradiction
  | cons p ps ih =>
    obtain ⟨k,c⟩ := p
    rw [List.lookup_cons] at m
    cases e : a == k <;> rw [e] at m
    · exact List.mem_cons_of_mem _ (ih m)
    obtain rfl := beq_iff_eq.mp e
    cases m
    exact List.mem_cons_self

private theorem natural_bound (fs : Fees) (xs : List Var) :
    natural (readFee fs) xs ≤ xs.length * (bits fs).length := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons v vs ih =>
    rw [natural,List.length_cons,Nat.succ_mul,Nat.add_comm]
    apply Nat.add_le_add ih
    rw [readFee]
    cases e : fs.lookup (v::vs,v) with
    | none => exact Nat.zero_le _
    | some b =>
      have h := bits_mem (lookup_mem e)
      simp only [bits_pair,frame_length,bits_nat] at h
      exact show b ≤ _ by omega

private theorem order_size (p : xs.Perm vars) : (bits xs).length = (bits vars).length := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp only [bits_cons,frame_length]; omega
  | trans _ _ a b => exact a.trans b

def rowUnit (fees : Fees) (vars : List Var) :=
  2*(2*(bits vars).length+1+(2*(bits vars).length+1+vars.length*(bits fees).length))+1

private theorem pair_size (fees : Fees) (vars : List Var) (n : Nat)
    (p : List Var × Choice) (m : p ∈ stage (readFee fees) vars n) :
    2*(bits p).length + 1 ≤ rowUnit fees vars := by
  obtain ⟨xs,c⟩ := p
  obtain ⟨sub,len,rfl⟩ := stage_item m
  obtain ⟨perm,le⟩ := entry_order (readFee fees) sub len
  have cost := Nat.le_trans (Nat.le_trans le (natural_bound _ _))
    (Nat.mul_le_mul_right _ sub.length_le)
  have short := bits_sub sub
  rw [bits_pair,frame_length,bits_choice,order_size perm,rowUnit]
  omega

theorem row_bound (fees : Fees) (vars : List Var) (n : Nat) :
    (bits (stage (readFee fees) vars n)).length ≤ 2^vars.length * rowUnit fees vars := by
  have aux (r : Row) (sub : r ⊆ stage (readFee fees) vars n) :
      (bits r).length ≤ r.length * rowUnit fees vars := by
    induction r with
    | nil => simp
    | cons p ps ih =>
      obtain ⟨m,t⟩ := List.cons_subset.mp sub
      rw [bits_cons,frame_length,List.length_cons,Nat.succ_mul ps.length,Nat.add_comm _ (rowUnit fees vars)]
      exact Nat.add_le_add (pair_size _ _ _ _ m) (ih t)
  exact Nat.le_trans (aux _ (fun _ m => m)) (Nat.mul_le_mul_right _ (stage_length ..))

end Stages


open Stages

variable {I : Type} {x : I → Bits} {vars xs : I → List Var} {v : I → Var}
  {fs : I → Fees} {row : I → Row} {n : I → Nat}

instance : Inhabited Choice := ⟨⟨[],0⟩⟩

theorem Build.lookupKey {α β : Type} [Wire α] [Wire β] [ExactWire α] [BEq α] [LawfulBEq α]
    [Inhabited α] [Inhabited β] {l : I → List (α × β)} {k : I → α}
    (a : Build x l) (b : Build x k) : Build x (fun i => (l i).lookup (k i)) := by
  have h := a.indexed (p := fun i t => k i == t.1) ((b.outer l).eqb (mapperEl x l).fst)
  refine (h.opt (r := Prod.snd) (Build.read (fun p : α × β => p)).snd).eq ?_
  intro i
  induction l i with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨j,d⟩ := p
    rw [List.lookup_cons,List.find?_cons]
    cases k i == j <;> simp [ih]

theorem Build.eraseVar (a : Build x xs) (b : Build x v) :
    Build x (fun i => (xs i).erase (v i)) := by
  have j := a.indexOf b
  refine ((a.take j).append (a.drop (j.add (Build.const _ 1)))).eq ?_
  intro i
  induction xs i with
  | nil => rfl
  | cons w ws ih =>
    rw [List.idxOf_cons,List.erase_cons]
    cases w == v i <;> simp [ih]

theorem Build.sumNat {l : I → List Nat} (a : Build x l) :
    Build x (fun i => (l i).sum) := by
  have init := Build.const x (0 : Nat)
  let op := fun (_ : I) (p q : Nat) => p+q
  have cap := accum a init op a.size (by
    intro i p q m
    have short := bits_mem m
    simp only [bits_nat,op] at *
    omega)
  refine (a.foldl init op ?_ cap).eq fun _ => List.sum_eq_foldl.symm
  have h := Build.extra (y := fun j : (I × Nat) × Nat => x j.1.1)
    (Build.read fun j => (j.1.2,j.2))
  exact h.fst.add h.snd

theorem Build.readFee (f : Build x fs) (a : Build x xs) (b : Build x v) :
    Build x (fun i => Stages.readFee (fs i) (xs i) (v i)) :=
  (f.lookupKey (a.pair b)).getD (Build.const _ 0)

private theorem suffix_sum (fee : Fee) (xs : List Var) :
    ((List.range xs.length).map (fun i => fee (xs.drop i) ((xs.drop i).headD default))).sum =
      natural fee xs := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.length_cons,List.range_succ_eq_map,List.map_cons,List.sum_cons,List.map_map,
      natural,← ih]
    simp [Function.comp_def]

theorem Build.natural (f : Build x fs) (a : Build x xs) :
    Build x (fun i => Bellman.natural (Stages.readFee (fs i)) (xs i)) := by
  let js := fun i => List.range (xs i).length
  have tail := (a.outer js).drop (mapperEl x js)
  refine ((a.length.range.mapEach (g := fun i j =>
    Stages.readFee (fs i) ((xs i).drop j) (((xs i).drop j).headD default))
    ((f.outer js).readFee tail (tail.hd default))).sumNat).eq fun _ => suffix_sum ..

theorem Build.rowGet (r : Build x row) (a : Build x xs) :
    Build x (fun i => Bellman.get (row i) (xs i)) :=
  (r.lookupKey a).getD (Build.const _ (Choice.mk [] 0))

theorem Build.alternative (f : Build x fs) (r : Build x row) (a : Build x xs) (b : Build x v) :
    Build x (fun i => Bellman.alternative (Stages.readFee (fs i)) (row i) (xs i) (v i)) := by
  have t := r.rowGet (a.eraseVar b)
  exact (b.cons t.orderOf).choice ((f.readFee a b).add t.costOf)


theorem Build.improveList {cs : I → List Choice} {c : I → Choice}
    (l : Build x cs) (a : Build x c) :
    Build x (fun i => (cs i).foldl improve (c i)) := by
  have cap := accum l a (fun _ => improve) l.size (by
    intro i p q m
    have short := bits_mem m
    unfold improve
    split <;> omega)
  refine l.foldl a _ ?_ cap
  have h := Build.extra (y := fun j : (I × Choice) × Choice => x j.1.1)
    (Build.read fun j => (j.1.2,j.2))
  exact ((h.snd.costOf.lt h.fst.costOf).cond h.snd h.fst).eq
    (fun _ => by simp only [improve,decide_eq_true_eq])

private theorem sweep_fold (cost : Var → Choice) (vs : List Var) (c : Choice) :
    (vs.map cost).foldl improve c = sweep cost vs c := by
  induction vs generalizing c with
  | nil => rfl
  | cons v vs ih => rw [List.map_cons,List.foldl_cons,sweep,ih]

theorem Build.pickRow (f : Build x fs) (r : Build x row) (a : Build x xs) :
    Build x (fun i => Bellman.pick (Stages.readFee (fs i)) (row i) (xs i)) := by
  have seed := a.choice (f.natural a)
  have options := a.mapEach (g := fun i => Bellman.alternative
    (Stages.readFee (fs i)) (row i) (xs i))
    ((f.outer xs).alternative (r.outer xs) (a.outer xs) (mapperEl x xs))
  exact (options.improveList seed).eq fun _ => sweep_fold ..

namespace Stages

def byMask (vars : List Var) (u : Bits) := ((vars.zip u).filter Prod.snd).map Prod.fst

theorem masks_eq (vars : List Var) :
    (SelectCode.entries vars.length).map (byMask vars) = keys vars := by
  induction vars with
  | nil => rfl
  | cons v vs ih =>
    rw [List.length_cons,SelectCode.entries,List.map_append,List.map_map,List.map_map,keys,← ih,
      List.map_map]
    rfl

end Stages

private theorem keepTrue {l : I → List (Var × Bool)} (a : Build x l) :
    Build x (fun i => (l i).filter Prod.snd) :=
  a.filterEach (p := fun _ => Prod.snd) (mapperEl x l).snd

theorem Build.keys (a : Build x vars) (cap : Small x (fun i => 2^(vars i).length)) :
    Build x (fun i => Bellman.keys (vars i)) := by
  let masks := fun i => SelectCode.entries (vars i).length
  have enum : Build x masks := a.length.entries cap
  have pairs := (a.outer masks).zip (mapperEl x masks)
  have good := keepTrue pairs
  have out := good.map (u := Prod.fst) (Build.read (fun y : Var × Bool => y)).fst
  exact (enum.mapEach (g := fun i => byMask (vars i)) out).eq fun _ => masks_eq _

theorem Build.groups (a : Build x vars) (cap : Small x (fun i => 2^(vars i).length))
    (b : Build x n) : Build x (fun i => Bellman.groups (vars i) (n i)) :=
  (a.keys cap).filterEach (p := fun i xs => xs.length == n i)
    ((mapperEl x _).length.natEq (b.outer _))

theorem Build.advanceRow (f : Build x fs) (a : Build x vars)
    (cap : Small x (fun i => 2^(vars i).length)) (b : Build x n) (r : Build x row) :
    Build x (fun i => (Bellman.groups (vars i) (n i)).map
      (fun ys => (ys,Bellman.pick (Stages.readFee (fs i)) (row i) ys))) := by
  let keys := fun i => Bellman.groups (vars i) (n i)
  have ys := mapperEl x keys
  exact (a.groups cap b).mapEach (g := fun i zs =>
    (zs,Bellman.pick (Stages.readFee (fs i)) (row i) zs))
    (ys.pair ((f.outer keys).pickRow (r.outer keys) ys))


private theorem unit_small (a : Build x vars) (f : Build x fs) :
    Small x (fun i => rowUnit (fs i) (vars i)) := by
  have one := Small.const x 1
  have two := Small.const x 2
  have size := (two.mul a.size).add one
  have width : Small x (fun i => (vars i).length) := a.size.mono (fun _ => length_le _)
  exact (two.mul (size.add (size.add (width.mul f.size)))).add one

theorem Small.keepFrame {m : I → Nat} (a : Small x m) (y : I → Bits) :
    Small (fun i => frame (x i) (y i)) m := by
  obtain ⟨p,h⟩ := a
  refine ⟨p,fun i => Nat.le_trans (h i) (p.mono ?_)⟩
  rw [frame_length]
  omega

namespace Stages
def start : Row := [([],⟨[],0⟩)]

def next (fees : Fees) (vars : List Var) (prev : Row) (j : Nat) : Row :=
  (groups vars (j+1)).map fun us => (us,Bellman.pick (readFee fees) prev us)

theorem fold_stage (fees : Fees) (vars : List Var) (n : Nat) :
    (List.range n).foldl (next fees vars) start = stage (readFee fees) vars n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.range_succ,List.foldl_append,ih]; rfl
end Stages

theorem Build.stages (f : Build x fs) (a : Build x vars)
    (cap : Small x (fun i => 2^(vars i).length)) (b : Build x n) :
    Build x (fun i => stage (Stages.readFee (fs i)) (vars i) (n i)) := by
  let op := fun i => Stages.next (fs i) (vars i)
  have lim : Acc x (fun i => List.range (n i)) (fun _ => Stages.start) op := by
    obtain ⟨p,h⟩ := cap.mul (unit_small a f)
    refine ⟨p,fun i u v e => ?_⟩
    change List.range (n i) = u ++ v at e
    have pre : u = List.range (Nat.min u.length (n i)) := by
      rw [← List.take_range,e,List.take_left]
    rw [pre]
    exact Nat.le_trans (by rw [show op i = Stages.next _ _ from rfl,fold_stage]
                           exact row_bound ..) (h i)
  refine (b.range.foldl (Build.const _ Stages.start) op ?_ lim).eq (fun _ => fold_stage ..)
  let ix := fun j : (I × Row) × Nat => j.1.1
  let raw := fun j : (I × Row) × Nat => bits (j.1.2,j.2)
  have p := Build.extra (y := fun j : (I × Row) × Nat => x j.1.1)
    (Build.read fun j => (j.1.2,j.2))
  exact ((f.reindex ix).keep raw).advanceRow ((a.reindex ix).keep raw)
    ((cap.reindex ix).keepFrame raw) (p.snd.add (Build.const _ 1)) p.fst

theorem Build.fromFees (f : Build x fs) (a : Build x vars)
    (cap : Small x (fun i => 2^(vars i).length)) :
    Build x (fun i => Stages.fromFees (fs i) (vars i)) :=
  (f.stages a cap a.length).rowGet a

#print axioms Build.fromFees


namespace Stages

/-- Enumeration order matters, even though the number of distinct
truth tables is invariant under simultaneous column permutations. -/
def assignments (vars : List Var) := (SelectCode.entries vars.length).map List.reverse

private theorem entries_last (n : Nat) :
    SelectCode.entries (n+1) = (SelectCode.entries n).flatMap
      (fun u => [u ++ [false],u ++ [true]]) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    conv => lhs; rw [SelectCode.entries,ih,List.map_flatMap,List.map_flatMap]
    conv => rhs; rw [SelectCode.entries,List.flatMap_append,List.flatMap_map,List.flatMap_map]
    rfl

theorem assignments_eq (vars : List Var) :
    (assignments vars).map (bindBits vars) = cube vars := by
  induction vars with
  | nil => rfl
  | cons v vs ih =>
    rw [cube,← ih,assignments,assignments,List.length_cons,entries_last,
      List.map_flatMap,List.map_flatMap,List.flatMap_map,List.flatMap_map]
    simp [List.reverse_append,bindBits]

theorem env_lookup (vs : List Var) (a : Bits) (v : Var) :
    ((vs.zip a).lookup v).getD false = bindBits vs a v := by
  induction vs generalizing a with
  | nil => rfl
  | cons w ws ih =>
    cases a with
    | nil => rfl
    | cons b bs =>
      rw [List.zip_cons_cons,List.lookup_cons,bindBits,assign]
      by_cases e : v = w
      · subst w; simp
      have no := Bool.eq_false_iff.mpr (fun t : (v == w) = true => e (beq_iff_eq.mp t))
      rw [no,if_neg e]
      exact ih _

def tableFn (vars : List Var) (words : List Bits) : Fn := fun a =>
  words.any fun u => Bank.matchesAt vars a (bindBits vars u)

theorem tableFn_eq (ds : List BDD) (vars : List Var) :
    tableFn vars (wordTable (Bank.scale ds)) = Bank.testCode ds vars := by
  funext a
  rw [Bank.testCode,← wordTable_eq,List.any_map]
  rfl

end Stages

variable {pre rest : I → List Var} {u w b : I → Bits} {ws : I → List Bits}

theorem Build.assignments (a : Build x vars) (cap : Small x (fun i => 2^(vars i).length)) :
    Build x (fun i => Stages.assignments (vars i)) :=
  (a.length.entries cap).map (u := List.reverse) (Build.read (fun t : Bits => t)).reverse

theorem Build.boundBit (vs : Build x vars) (a : Build x u) (k : Build x v) :
    Build x (fun i => bindBits (vars i) (u i) (v i)) :=
  (((vs.zip a).lookupKey k).getD (Build.const x false)).eq (fun _ => env_lookup ..)

theorem Build.mixedBit (p : Build x pre) (a : Build x u) (r : Build x rest) (d : Build x b)
    (k : Build x v) :
    Build x (fun i => mix (pre i) (bindBits (pre i) (u i)) (bindBits (rest i) (b i)) (v i)) :=
  ((p.contains k).cond (p.boundBit a k) (r.boundBit d k)).eq (fun _ => by simp [mix])

theorem Build.matchesSlice (vs : Build x vars) (t : Build x w)
    (p : Build x pre) (a : Build x u) (r : Build x rest) (d : Build x b) :
    Build x (fun i => Bank.matchesAt (vars i)
      (mix (pre i) (bindBits (pre i) (u i)) (bindBits (rest i) (b i)))
      (bindBits (vars i) (w i))) := by
  have k := mapperEl x vars
  have input := (p.outer vars).mixedBit (a.outer vars) (r.outer vars) (d.outer vars) k
  have stored := (vs.outer vars).boundBit (t.outer vars) k
  exact vs.allEach (p := fun i v =>
    mix (pre i) (bindBits (pre i) (u i)) (bindBits (rest i) (b i)) v ==
    bindBits (vars i) (w i) v) (input.eqb stored)

theorem Build.sliceValue (vs : Build x vars) (words : Build x ws)
    (p : Build x pre) (a : Build x u) (r : Build x rest) (d : Build x b) :
    Build x (fun i => slice (tableFn (vars i) (ws i)) (pre i)
      (bindBits (pre i) (u i)) (bindBits (rest i) (b i))) :=
  words.anyEach (p := fun i t => Bank.matchesAt (vars i)
    (mix (pre i) (bindBits (pre i) (u i)) (bindBits (rest i) (b i)))
    (bindBits (vars i) t))
    ((vs.outer ws).matchesSlice (mapperEl x ws) (p.outer ws) (a.outer ws) (r.outer ws) (d.outer ws))


namespace Stages

def atMask (vs : List Var) (ws : List Bits) (pre : List Var) (u : Bits) :=
  slice (tableFn vs ws) pre (bindBits pre u)

theorem one_tables (vs : List Var) (ws : List Bits) (pre : List Var) (v : Var) :
    (((assignments pre).filter (fun u => varies vs v (atMask vs ws pre u))).map
      (fun u => truth vs (atMask vs ws pre u))).eraseDups =
      tables [tableFn vs ws] vs pre v := by
  rw [tables,residuals,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    ← assignments_eq pre,List.map_map,List.filter_map,List.map_map]
  rfl

end Stages

theorem Build.truth (vs : Build x vars) (cap : Small x (fun i => 2^(vars i).length))
    (words : Build x ws) (p : Build x pre) (a : Build x u) :
    Build x (fun i => Bellman.truth (vars i) (atMask (vars i) (ws i) (pre i) (u i))) := by
  let rows := fun i => Stages.assignments (vars i)
  have m := (vs.outer rows).sliceValue (words.outer rows) (p.outer rows)
    (a.outer rows) (vs.outer rows) (mapperEl x rows)
  refine ((vs.assignments cap).mapEach (g := fun i b =>
    atMask (vars i) (ws i) (pre i) (u i) (bindBits (vars i) b)) m).eq ?_
  intro i
  rw [Bellman.truth,← assignments_eq,List.map_map]
  rfl

theorem Build.varies (vs : Build x vars) (cap : Small x (fun i => 2^(vars i).length))
    (words : Build x ws) (p : Build x pre) (a : Build x u) (k : Build x v) :
    Build x (fun i => Bellman.varies (vars i) (v i)
      (atMask (vars i) (ws i) (pre i) (u i))) := by
  let rows := fun i => Stages.assignments (vars i)
  let read := fun i (b : Bool) t =>
    atMask (vars i) (ws i) (pre i) (u i) (assign (bindBits (vars i) t) (v i) b)
  have test (b : Bool) : Mapper x rows (fun i => read i b) :=
    (vs.outer rows).sliceValue (words.outer rows) (p.outer rows) (a.outer rows)
      ((k.cons vs).outer rows) ((Build.const _ b).cons (mapperEl x rows))
  have compare : Mapper x rows (fun i t => read i false t != read i true t) := by
    refine (Build.not (Build.eqb (test false) (test true))).eq ?_
    intro i
    simp [bne]
  refine ((vs.assignments cap).anyEach compare).eq ?_
  intro i
  rw [Bellman.varies,← assignments_eq,List.any_map]
  rfl

theorem Build.oneCharge (vs : Build x vars) (cap : Small x (fun i => 2^(vars i).length))
    (words : Build x ws) (a : Build x xs) (k : Build x v) :
    Build x (fun i => charge [tableFn (vars i) (ws i)] (vars i) (xs i) (v i)) := by
  let pre := fun i => past (vars i) (xs i)
  have p : Build x pre := vs.filterEach (p := fun i t => !(xs i).contains t)
    ((a.outer vars).contains (mapperEl x vars)).not
  have lim : Small x (fun i => 2^(pre i).length) := cap.mono
    (fun _ => Nat.pow_le_pow_right (by decide) (List.length_filter_le _ _))
  let idx := fun i => Stages.assignments (pre i)
  let chosen := fun i => (idx i).filter (fun u =>
    Bellman.varies (vars i) (v i) (atMask (vars i) (ws i) (pre i) u))
  have good : Build x chosen := (p.assignments lim).filterEach
    (p := fun i u => Bellman.varies (vars i) (v i) (atMask (vars i) (ws i) (pre i) u))
    ((vs.outer idx).varies (cap.member idx) (words.outer idx) (p.outer idx)
      (mapperEl x idx) (k.outer idx))
  have tab := good.mapEach
    (g := fun i u => Bellman.truth (vars i) (atMask (vars i) (ws i) (pre i) u))
    ((vs.outer chosen).truth (cap.member chosen) (words.outer chosen) (p.outer chosen)
      (mapperEl x chosen))
  exact tab.eraseDups.length.eq (fun i => congrArg List.length (one_tables ..))


theorem Build.onePrepare (vs : Build x vars) (cap : Small x (fun i => 2^(vars i).length))
    (words : Build x ws) :
    Build x (fun i => prepare (charge [tableFn (vars i) (ws i)] (vars i)) (vars i)) := by
  let all := fun i => Bellman.keys (vars i)
  let row := fun i xs => (vars i).map (fun v =>
    ((xs,v),charge [tableFn (vars i) (ws i)] (vars i) xs v))
  have step : Mapper x all row := by
    let axes := fun j : Member all => vars j.val.1
    let raw := fun j : Member all => frame (x j.val.1) (bits j.val.2)
    have h : Build raw axes := vs.outer all
    have a := mapperEl x all
    have k := mapperEl raw axes
    have fee := (h.outer axes).oneCharge ((cap.member all).member axes)
      ((words.outer all).outer axes) (a.outer axes) k
    exact h.mapEach (g := fun j v => ((j.val.2,v),
      charge [tableFn (vars j.val.1) (ws j.val.1)] (vars j.val.1) j.val.2 v))
      (((a.outer axes).pair k).pair fee)
  exact (vs.keys cap).flatMapEach (p := row) step

theorem Build.oneSolve (vs : Build x vars) (cap : Small x (fun i => 2^(vars i).length))
    (words : Build x ws) :
    Build x (fun i => Bellman.solve [tableFn (vars i) (ws i)] (vars i)) :=
  ((vs.onePrepare cap words).fromFees vs cap).eq fun _ => fromFees_eq ..

variable {ds : I → List BDD}

/-- The solver needs only selector names and their codewords.
No representation of an arbitrary Lean function is an input wire. -/
theorem Build.guard (vs : Build x vars) (cap : Small x (fun i => 2^(vars i).length))
    (words : Build x (fun i => Machine.wordTable (Bank.scale (ds i)))) :
    Build x (fun i => Bellman.guard (ds i) (vars i)) :=
  (vs.oneSolve cap words).orderOf.eq fun _ => by rw [tableFn_eq]; rfl

theorem Build.selectorOrder (a : ∀ i, Bank.Storage (ds i) (xs i))
    (vs : Build x (fun i => (a i).τ))
    (forest : Build x (fun i => count (ds i) + (ds i).length)) :
    Build x (fun i => Bank.choose (ds i) (a i).τ) := by
  have size : Small x (fun i => count (ds i) + (ds i).length) :=
    forest.size.mono (fun i => by simp)
  have bound : Small x (fun i => 2^(a i).τ.length) :=
    size.selectRadius.mono fun i => by rw [(a i).len]; exact Nat.le_refl _
  have t : Build x (fun i => Machine.wordTable (Bank.scale (ds i))) := forest.radiusWords
  exact (vs.guard (ds := ds) bound t).eq fun i => Bellman.guard_eq (a i)

#print axioms Build.onePrepare
#print axioms Build.oneSolve
#print axioms Build.selectorOrder
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Machine
