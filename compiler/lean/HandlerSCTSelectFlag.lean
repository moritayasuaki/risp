import HandlerSCTSelectSATBits
import HandlerSCTSingleCompose

/-!
Read SAT from the first of two distinguished tests in any optimal order.
Ordinary tokens carry a test index. The two distinguished test names
have dedicated short tokens. No price or optimality certificate is
part of the solver's output. Comparing these tests avoids a separate
polynomial-time price checker in the order-to-SAT transfer.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.SelectFlag
open SingleSAT SinglePivot SingleCosts SingleTime SingleCompose

/-- Slot zero is reserved for tags, so the data labels start at
slot one just as in the tagged forest. -/
def dataLabel (v : Test) : Var := label (some (index v))
def pivot : Var := dataLabel none
def flag : Var := dataLabel (some 0)
/-- All ordered literal lists of width at most k over n variables.
This is a counting argument only. No enumeration is needed at runtime. -/
private def clauses (n : Nat) : Nat → CNF
  | 0 => [[]]
  | k+1 => [] :: ((List.range n).flatMap fun i =>
      (clauses n k).map ((i,true) :: ·) ++ (clauses n k).map ((i,false) :: ·))

private theorem clauses_size (n k : Nat) : (clauses n k).length ≤ (2*n+1)^k := by
  induction k with
  | zero => simp [clauses]
  | succ k ih =>
    have len (xs : List Nat) :
        (xs.flatMap fun i =>
          (clauses n k).map ((i,true) :: ·) ++ (clauses n k).map ((i,false) :: ·)).length =
          2*xs.length*(clauses n k).length := by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        rw [List.flatMap_cons,List.length_append,ih,List.length_append,List.length_map,
          List.length_map,List.length_cons,Nat.mul_succ,Nat.add_mul]
        omega
    rw [clauses,List.length_cons,len,List.length_range,Nat.pow_succ,Nat.mul_comm _ (2*n+1),
      Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ ih) (Nat.pow_pos (by omega))

private theorem clause_nd (f : CNF) : f.eraseDups.Nodup := by
  match f with
  | [] => simp
  | _ :: _ =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups],clause_nd _⟩
termination_by f.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem dedup_bound {f : CNF} {k : Nat} (w : Width f k) :
    f.eraseDups.length ≤ (2*arity f + 1)^k := by
  refine Nat.le_trans (size_le (clause_nd f) ?_) (clauses_size _ _)
  intro c h
  have mem := List.mem_eraseDups.mp h
  have len := w c mem
  have bound (l) (m : l ∈ c) := SelectBits.literal_bound mem m
  clear mem h w
  induction k generalizing c with
  | zero => simp at len; simp [len,clauses]
  | succ k ih =>
    cases c with
    | nil => exact List.mem_cons_self
    | cons l c =>
      obtain ⟨i,b⟩ := l
      have m := bound _ List.mem_cons_self
      have rest := ih (Nat.le_of_succ_le_succ len) (fun l h => bound l (List.mem_cons_of_mem _ h))
      apply List.mem_cons_of_mem
      refine List.mem_flatMap.mpr ⟨i,List.mem_range.mpr m,?_⟩
      cases b
      · exact List.mem_append_right _ (List.mem_map_of_mem rest)
      · exact List.mem_append_left _ (List.mem_map_of_mem rest)

def positive : Lit := (0,true)
def shifted (l : Lit) : Lit := (l.1+1,l.2)

def duplicate (c : List Lit) : CNF :=
  let tail := c.map shifted
  [positive::tail,positive::positive::tail]

/-- Bit zero is fresh. Source indices move up one. With the flag set
the unique unit clause fails. With it clear each violated source
clause costs two. Duplicates in the source can be removed first. -/
def boost (f : CNF) : CNF := [(0,false)] :: f.flatMap duplicate

theorem boost_width {f : CNF} {k : Nat} (h : Width f k) : Width (boost f) (k+2) := by
  intro c mem
  rcases List.mem_cons.mp mem with rfl|m
  · simp
  obtain ⟨d,md,hd⟩ := List.mem_flatMap.mp m
  have := h d md
  simp only [duplicate,List.mem_cons,List.not_mem_nil,or_false] at hd
  rcases hd with rfl|rfl <;> simp <;> omega

theorem boost_length (f : CNF) : (boost f).length = 2*f.length + 1 := by
  suffices (f.flatMap duplicate).length = 2*f.length by rw [boost,List.length_cons,this]
  induction f with
  | nil => rfl
  | cons c cs ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]
    rfl

theorem boost_arity (f : CNF) : arity (boost f) ≤ arity f + 1 := by
  suffices ∀ xs : List Lit, ∀ n, n ≤ arity f+1 → (∀ l ∈ xs, l.1 ≤ arity f) →
      xs.foldl (fun r l => max r (l.1+1)) n ≤ arity f+1 by
    apply this _ 0 (Nat.zero_le _)
    intro l m
    obtain ⟨c,mc,ml⟩ := List.mem_flatten.mp m
    rcases List.mem_cons.mp mc with rfl|mem
    · obtain rfl := List.mem_singleton.mp ml; exact Nat.zero_le _
    obtain ⟨d,md,cd⟩ := List.mem_flatMap.mp mem
    have shifted_bound (x) (h : x ∈ d.map shifted) : x.1 ≤ arity f := by
      obtain ⟨z,mz,rfl⟩ := List.mem_map.mp h
      exact SelectBits.literal_bound md mz
    simp only [duplicate,List.mem_cons,List.not_mem_nil,or_false] at cd
    rcases cd with rfl|rfl
    · rcases List.mem_cons.mp ml with rfl|m
      · exact Nat.zero_le _
      exact shifted_bound _ m
    · simp only [List.mem_cons] at ml
      rcases ml with rfl|rfl|m
      · exact Nat.zero_le _
      · exact Nat.zero_le _
      exact shifted_bound _ m
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro n h m
    have head := m _ List.mem_cons_self
    exact ih _ (Nat.max_le.mpr ⟨h,Nat.succ_le_succ head⟩) (fun _ e => m _ (List.mem_cons_of_mem _ e))

private theorem arity_le {f : CNF} {b : Nat} (h : ∀ c ∈ f, ∀ l ∈ c, l.1 < b) :
    arity f ≤ b := by
  suffices ∀ xs : List Lit, ∀ n, n ≤ b → (∀ l ∈ xs, l.1 < b) →
      xs.foldl (fun r l => max r (l.1+1)) n ≤ b by
    apply this _ 0 (Nat.zero_le _)
    intro l m
    obtain ⟨c,mc,ml⟩ := List.mem_flatten.mp m
    exact h c mc l ml
  intro xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    intro n le m
    exact ih _ (Nat.max_le.mpr ⟨le,m _ List.mem_cons_self⟩)
      (fun _ e => m _ (List.mem_cons_of_mem _ e))

theorem arity_dedup (f : CNF) : arity f.eraseDups = arity f :=
  Nat.le_antisymm
    (arity_le fun _ m _ h => SelectBits.literal_bound (List.mem_eraseDups.mp m) h)
    (arity_le fun _ m _ h => SelectBits.literal_bound (List.mem_eraseDups.mpr m) h)

theorem boost_arity_eq (f : CNF) : arity (boost f) = arity f + 1 := by
  have one : 1 ≤ arity (boost f) := SelectBits.literal_bound (c := [(0,false)])
    List.mem_cons_self List.mem_cons_self
  suffices arity f ≤ arity (boost f) - 1 from Nat.le_antisymm (boost_arity f) (by omega)
  apply arity_le
  intro c mc x mx
  have inC : positive :: c.map shifted ∈ boost f :=
    List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c,mc,List.mem_cons_self⟩)
  have le : x.1 + 1 < arity (boost f) :=
    SelectBits.literal_bound inC (List.mem_cons_of_mem _ (List.mem_map_of_mem mx))
  omega

theorem data_count (f : CNF) :
    (testSet (boost f.eraseDups)).length = arity f + 2 := by
  rw [universe_length,boost_arity_eq,arity_dedup]

theorem pair_bound {f : CNF} {k : Nat} (w : Width f k) :
    (compile (boost f.eraseDups)).pairs.length ≤
      2^(k+2) * (k+2) * (2 * (2*arity f + 1)^k + 1) := by
  refine Nat.le_trans (compile_bounds (boost_width (width w))).1 (Nat.mul_le_mul_left _ ?_)
  rw [boost_length]
  exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (dedup_bound w)) _

def misses (f : CNF) (a : Nat → Bool) : Nat :=
  f.countP (fun c => !c.any (holds a))

theorem zero_iff (f : CNF) (a : Nat → Bool) :
    misses f a = 0 ↔ ∀ c ∈ f, c.any (holds a) = true := by
  simp only [misses,List.countP_eq_zero,Bool.not_eq_true,
    show ∀ b : Bool, (!b) = false ↔ b = true by decide]

theorem boost_score (f : CNF) (a : Nat → Bool) :
    misses (boost f) a = if a 0 then 1 else 2 * misses f (fun i => a (i+1)) := by
  have aux : misses (f.flatMap duplicate) a =
      if a 0 then 0 else 2 * misses f (fun i => a (i+1)) := by
    induction f with
    | nil => simp [misses]
    | cons c cs ih =>
      unfold misses at ih ⊢
      have eq : (c.map shifted).any (holds a) = c.any (holds (fun i => a (i+1))) := by
        rw [List.any_map]; rfl
      rw [List.flatMap_cons,List.countP_append,ih]
      cases b : a 0 <;> cases h : c.any (holds (fun i => a (i+1))) <;>
        simp [duplicate,eq,h,show holds a positive = a 0 by simp [holds,positive],b]
        <;> omega
  unfold misses at aux ⊢
  rw [boost,List.countP_cons,aux]
  cases h : a 0 <;> simp [holds,h]

private theorem witness {f : CNF} (yes : Sat f) :
    ∃ o, misses (boost f) (assignment o) = 0 := by
  obtain ⟨a,h⟩ := yes
  let x : Nat → Bool := fun i => if i = 0 then false else a (i-1)
  let o := realize (arity f+1) x
  have off : assignment o 0 = false := realized x (Nat.succ_pos _)
  refine ⟨o,?_⟩
  rw [boost_score,off,if_neg (by decide)]
  have all : misses f (fun i => assignment o (i+1)) = 0 := by
    rw [zero_iff]
    intro c m
    obtain ⟨l,ml,v⟩ := List.any_eq_true.mp (h c m)
    refine List.any_eq_true.mpr ⟨l,ml,?_⟩
    have same : assignment o (l.1+1) = a l.1 := by
      rw [show assignment o (l.1+1) = _ from
        realized x (Nat.succ_lt_succ (SelectBits.literal_bound m ml))]
      simp [x]
    simpa only [holds,same] using v
  rw [all,Nat.mul_zero]

theorem optimal_flag {f : CNF} {o : Order}
    (best : ∀ u, misses (boost f) (assignment o) ≤ misses (boost f) (assignment u)) :
    (!assignment o 0) = true ↔ Sat f := by
  constructor
  · intro no
    let u := realize 1 (fun _ => true)
    have yes : assignment u 0 = true := realized _ (by decide : 0 < 1)
    have le := best u
    have off : assignment o 0 = false := by simpa using no
    rw [boost_score,boost_score,off,yes] at le
    refine ⟨_,(zero_iff f (fun i => assignment o (i+1))).mp ?_⟩
    simp at le
    omega
  · intro sat
    obtain ⟨u,h⟩ := witness sat
    have le := best u
    rw [h,boost_score] at le
    cases e : assignment o 0 <;> simp_all

/-- The two named tests have short tokens. Every other test uses its
index in the input order. The output has no header or price. -/
def token (q : PolyQuery) (v : Var) : Bits :=
  if v = pivot then [true,true] else
  if v = flag then [true,false] else
    false :: (List.replicate (q.tests.idxOf v) false ++ [true])

def order : PolyOrderEncoding := fun q ys => ys.flatMap (token q)

def precedes (ys : List Var) : Bool := decide (ys.idxOf pivot < ys.idxOf flag)

/-- Projecting a permutation to any subsequence retaining the two
distinguished names preserves the comparison. -/
theorem precedes_sublist {xs ys : List Var} (sub : xs.Sublist ys)
    (nd : ys.Nodup) (p : pivot ∈ xs) (f : flag ∈ xs) : precedes ys = precedes xs := by
  have step (x : Var) (xs : List Var) (hp : x ≠ pivot) (hf : x ≠ flag) :
      precedes (x :: xs) = precedes xs := by
    simp [precedes,List.idxOf_cons,show (x == pivot) = false by simp [hp],
      show (x == flag) = false by simp [hf]]
  induction sub with
  | slnil => contradiction
  | @cons xs ys x sub ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    have hp : x ≠ pivot := fun e => absent (e ▸ sub.subset p)
    have hf : x ≠ flag := fun e => absent (e ▸ sub.subset f)
    exact (step _ _ hp hf).trans (ih tail p f)
  | @cons_cons xs ys x sub ih =>
    by_cases hp : x = pivot
    · subst x
      simp [precedes,List.idxOf_cons,show (pivot == flag) = false by decide]
    by_cases hf : x = flag
    · subst x
      simp [precedes,List.idxOf_cons]
    rw [step _ _ hp hf,step _ _ hp hf]
    exact ih (List.nodup_cons.mp nd).2
      ((List.mem_cons.mp p).resolve_left (Ne.symm hp))
      ((List.mem_cons.mp f).resolve_left (Ne.symm hf))

private def zeros : Bits → Nat × Bits
  | [] => (0,[])
  | true::s => (0,s)
  | false::s =>
    let p := zeros s
    (p.1+1,p.2)

private theorem zeros_eq (i : Nat) (s : Bits) :
    zeros (List.replicate i false ++ true::s) = (i,s) := by
  induction i with
  | zero => rfl
  | succ i ih => simp [List.replicate_succ,zeros,ih]

private def readTest (q : PolyQuery) : Bits → Var × Bits
  | true::b::s => (if b then pivot else flag,s)
  | false::s =>
    let p := zeros s
    (q.tests[p.1]?.getD pivot,p.2)
  | _ => (pivot,[])

def decode (q : PolyQuery) : Nat → Bits → List Var
  | 0,_ => []
  | n+1,s =>
    let p := readTest q s
    p.1 :: decode q n p.2

private theorem read_test (q : PolyQuery) {v : Var} (m : v ∈ q.tests) (s : Bits) :
    readTest q (token q v ++ s) = (v,s) := by
  have lookup {xs : List Var} (h : v ∈ xs) : xs[xs.idxOf v]? = some v := by
    induction xs with
    | nil => contradiction
    | cons y ys ih =>
      by_cases eq : y = v
      · subst y; simp
      · have tail := (List.mem_cons.mp h).resolve_left (Ne.symm eq)
        simpa [List.idxOf_cons,show (y == v) = false from by simp [eq]] using ih tail
  unfold token
  split
  · rename_i eq; subst v; rfl
  split
  · rename_i eq; subst v; rfl
  simp [readTest,zeros_eq,lookup m]

theorem order_roundtrip (q : PolyQuery) (ys : List Var) (p : ys.Perm q.tests) :
    decode q q.tests.length (order q ys) = ys := by
  have aux (xs : List Var) (inside : xs ⊆ q.tests) : decode q xs.length (order q xs) = xs := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      rw [List.length_cons,decode,order,List.flatMap_cons,read_test q (inside List.mem_cons_self)]
      exact congrArg (List.cons x) (ih (List.cons_subset.mp inside).2)
  rw [← p.length_eq]
  exact aux ys p.subset

theorem order_size (q : PolyQuery) (ys : List Var) (p : ys.Perm q.tests) :
    (order q ys).length ≤ (q.tests.length+2)*q.tests.length := by
  suffices ∀ xs, (order q xs).length ≤ (q.tests.length+2)*xs.length by
    simpa [p.length_eq] using this ys
  intro xs
  induction xs with
  | nil => simp [order]
  | cons x xs ih =>
    have size : (token q x).length ≤ q.tests.length + 2 := by
      unfold token
      have le := (List.idxOf_le_length (l := q.tests) (a := x))
      split
      · simp
      split <;> simp <;> omega
    rw [order,List.flatMap_cons,List.length_append,List.length_cons,Nat.mul_succ,Nat.add_comm]
    exact Nat.add_le_add ih size

private theorem pop (b : Bool) (s : Bits) :
    Exec (.pop 0) (SingleTime.start (b::s)) (SingleTime.start s) 1 := by
  have e := Exec.pop (i := 0) (m := SingleTime.start (b::s))
  rw [show put (SingleTime.start (b::s)) 0 ((SingleTime.start (b::s)) 0).tail =
    SingleTime.start s by funext i; cases i <;> rfl] at e
  exact e

private def gap : Code := .loop 0 (some true) (.pop 0)
private def step : Code := .seq (.pop 0) (.seq gap (.pop 0))
private def skip : Code := .loop 0 (some true) step

private theorem gap_run (i : Nat) (s : Bits) :
    Run gap (List.replicate i false ++ true::s) (true::s) (2*i+1) := by
  induction i with
  | zero => exact .stop rfl
  | succ i ih =>
    rw [List.replicate_succ,List.cons_append,Nat.mul_succ,show 2*i+2+1 = 1+(2*i+1)+1 by omega]
    exact .more (by simp [SingleTime.start,put]) (pop false _) ih

private theorem skip_run {q : PolyQuery} {ys : List Var}
    (has : pivot ∈ ys ∨ flag ∈ ys) :
    ∃ tail t, Run skip (order q ys) (true :: precedes ys :: tail) t ∧
      t + tail.length ≤ 4*(order q ys).length+1 := by
  induction ys with
  | nil => simp at has
  | cons x xs ih =>
    rw [order,List.flatMap_cons]
    by_cases hp : x = pivot
    · subst x
      have bit : precedes (pivot :: xs) = true := by
        simp [precedes,List.idxOf_cons,show (pivot == flag) = false by decide]
      rw [bit]
      exact ⟨xs.flatMap (token q),1,.stop rfl,by
        simp [token]; omega⟩
    by_cases hf : x = flag
    · subst x
      have bit : precedes (flag :: xs) = false := by simp [precedes]
      rw [bit]
      exact ⟨xs.flatMap (token q),1,.stop rfl,by
        simp [token,hp]; omega⟩
    have keep : pivot ∈ xs ∨ flag ∈ xs := has.imp
      (fun h => (List.mem_cons.mp h).resolve_left (Ne.symm hp))
      (fun h => (List.mem_cons.mp h).resolve_left (Ne.symm hf))
    obtain ⟨tail,t,run,le⟩ := ih keep
    have bit : precedes (x :: xs) = precedes xs := by
      simp [precedes,List.idxOf_cons,show (x == pivot) = false by simp [hp],
        show (x == flag) = false by simp [hf]]
    have one := Exec.seq (pop false _) (Exec.seq (gap_run (q.tests.idxOf x) (order q xs))
      (pop true _))
    rw [bit]
    simp only [token,if_neg hp,if_neg hf,List.cons_append,List.append_assoc]
    refine ⟨tail,_,Exec.more (by simp [SingleTime.start,put]) one run,?_⟩
    simp only [order,List.length_cons,List.length_append,List.length_replicate] at le ⊢
    omega

private def answer (b : Bool) : Code := .seq SelectBits.clear (.push 0 b)
private def first : Code := .branch 0 (some true) (answer true) (answer false)
def readOrder : Code := .seq skip (.seq (.pop 0) first)

private theorem first_run (b : Bool) (tail : Bits) :
    Run first (b::tail) [b] (2*(tail.length+1)+4) := by
  have push : Run (.push 0 b) [] [b] 1 := by
    have e := Exec.push (i := 0) (m := SingleTime.start []) (b := b)
    rw [show put (SingleTime.start []) 0 (b::SingleTime.start [] 0) = SingleTime.start [b] by
      funext i; cases i <;> rfl] at e
    exact e
  have read := Exec.seq (SelectBits.clear_run (b::tail)) push
  cases b
  · exact .no (by simp [SingleTime.start,put]) read
  · exact .yes rfl read

theorem read_order (q : PolyQuery) (ys : List Var) (m : pivot ∈ ys ∨ flag ∈ ys) :
    ∃ t, Run readOrder (order q ys) [precedes ys] t ∧ t ≤ 8*(order q ys).length+11 := by
  obtain ⟨tail,t,run,le⟩ := skip_run (q := q) m
  refine ⟨_,Exec.seq run (Exec.seq (pop true _) (first_run _ tail)),?_⟩
  omega

/-- Projection statements retain one comparison while transporting an
order. Both concern permutation geometry, without a SAT assumption. -/
def TracksTags {gs k} (tags : Tagged gs k) : Prop :=
  ∀ ys, ys.Perm tags.xs →
    2 * tags.base + tags.spare ≤ 2 * problem.cost tags.ds ys ∨
    ∃ o, (tags.base : Int) + total o gs ≤ problem.cost tags.ds ys ∧
      precedes ys = !assignment o 0

def TracksRoot {ds xs} (s : Wrapped ds xs) : Prop :=
  ∀ zs, zs.Perm s.q.tests →
    s.guardCost + 1 + count ds < problem.cost [s.q.root] zs ∨
    ∃ ys, ys.Perm xs ∧ s.guardCost + 1 + problem.cost ds ys ≤ problem.cost [s.q.root] zs ∧
      precedes zs = precedes ys

structure MarkedForest (f : CNF) (k : Nat) where
  tags : Tagged (compile f).pairs k
  single : Wrapped tags.ds tags.xs
  names : pivot ∈ single.q.tests ∧ flag ∈ single.q.tests
  tagOrder : TracksTags tags
  rootOrder : TracksRoot single

abbrev Marked (f : CNF) (k : Nat) := MarkedForest (boost f) (k+2)

theorem extract {f : CNF} {k : Nat} (w : Width f k) (r : Marked f k)
    {zs : List Var} (p : zs.Perm r.single.q.tests)
    (opt : ∀ other, other.Perm r.single.q.tests →
      problem.cost [r.single.q.root] zs ≤ problem.cost [r.single.q.root] other) :
    precedes zs = true ↔ Sat f := by
  have first (ys) (perm : List.Perm ys r.tags.xs) :
      problem.cost [r.single.q.root] zs ≤
        r.single.guardCost + 1 + problem.cost r.tags.ds ys := by
    obtain ⟨zs',mem,le⟩ := r.single.place ys perm
    exact Nat.le_trans (opt zs' mem) le
  rcases r.rootOrder zs p with high|⟨ys,perm,cheap,same⟩
  · have le := first r.tags.xs .rfl
    rw [baseline r.tags.live r.tags.sorted] at le
    omega
  have bound (o : Order) :
      (problem.cost r.tags.ds ys : Int) ≤ r.tags.base + total o (compile (boost f)).pairs := by
    obtain ⟨ys',mem,price⟩ := r.tags.place o
    have le := first ys' mem
    omega
  have width' := boost_width w
  rcases r.tagOrder ys perm with high | ⟨o,low,bits⟩
  · have room := r.tags.room
    have fixed := bound naming
    rw [total_eq naming width'] at fixed
    have cap := (price_bound naming (compile_bounds width').2).2
    omega
  rw [same,bits]
  apply optimal_flag
  intro u
  have hi := bound u
  rw [total_eq o width'] at low
  rw [total_eq u width'] at hi
  have lhs := compile_value o (boost f)
  have rhs := compile_value u (boost f)
  unfold value at lhs rhs
  unfold misses
  omega

/-- Finite programs charge at least one step for every new output bit. -/
private theorem growth {p x y t} (h : Exec p x y t) (i : Nat) :
    (y i).length ≤ (x i).length + t := by
  induction h with
  | skip => omega
  | push =>
    unfold put
    split <;> subst_vars <;> simp
  | pop =>
    unfold put
    split <;> subst_vars <;> simp <;> omega
  | seq | yes | no | stop | more => omega

theorem output_size {p x y t} (run : Run p x y t) : y.length ≤ x.length + t :=
  growth run 0

theorem tests_le (q : PolyQuery) : q.tests.length ≤ (SelectBits.query q).length := by
  unfold SelectBits.query SelectBits.serialize SelectBits.table
  rw [SelectBits.num_length]
  change q.tests.length ≤ q.tests.length + 1 + _
  omega


/-- Remaining construction obligation. The finite program must emit the
actual shared diagram for the marked gadgets, without needing to solve
SAT or compute a price. Its time is measured on the raw bit strings. -/
def Built : Prop :=
  ∀ k, ∃ (degree c : Nat) (producer : Code) (poly : Poly),
    ∀ f, Width f k → ∃ (r : Marked f.eraseDups k) (t : Nat),
      Run producer (SelectBits.sat f) (SelectBits.query r.single.q) t ∧
      r.single.q.Compact degree ∧
      r.single.q.tests.length ≤ arity f + c * (arity f + 2).log2 ∧
      t ≤ poly.atN (SingleTime.input SelectBits.sat f)

private def overhead : Nat → Poly
  | 0 => .num 1
  | c+1 => .mul (overhead c) (.add .arg (.num 2))

private theorem overhead_eq (c n : Nat) : (overhead c).atN n = (n+2)^c := by
  induction c with
  | zero => rfl
  | succ c ih => simp only [overhead,Poly.atN,ih,Nat.pow_succ]

private theorem charges {b t u v s e g l w : Nat}
    (et : 0 < e) (gen : t ≤ g) (bits : b ≤ l) (work : u ≤ w * e)
    (out : s ≤ b+u) (scan : v ≤ 8*s + 11) :
    t + (21*b+9) + 1 + (2*b+1) + (u+v+1) + 1 ≤ (g + 31*l + 24 + 9*w) * e := by
  rw [Nat.add_mul,Nat.mul_assoc 9]
  have := Nat.le_mul_of_pos_right (g+31*l+24) et
  omega

/-- The marked pair recovers the SAT answer from the optimizer alone.
The output bit length is charged against the solver's own time. -/
theorem transfer (built : Built) (k d : Nat) (hd : d ≥ 2) :
    ∃ degree, FastOrderRate SelectBits.query order degree d → FastSAT SelectBits.sat k d := by
  obtain ⟨degree,c,make,p,shape⟩ := built k
  refine ⟨degree,?_⟩
  rintro ⟨solve,w,alg⟩
  let len : Poly := .add .arg p
  let scale : Poly := .add len len
  let runCost : Poly := (w.comp scale).mul (overhead c)
  let fixed : Poly := .add (.add p (.mul (.num 31) len)) (.num 24)
  refine ⟨.seq make SelectBits.frameOne,.seq solve readOrder,
           .add fixed (.mul (.num 9) runCost),?_⟩
  intro f fw
  obtain ⟨r,t,emit,small,nBound,time⟩ := shape f fw
  let q := r.single.q
  obtain ⟨ys,u,result,perm,best,price⟩ := alg q small
  obtain ⟨v,scan,scanBound⟩ := read_order q ys (.inl (perm.symm.subset r.names.1))
  have produce := SelectBits.package_run emit
  have batch : Batch (.seq solve readOrder) [SelectBits.query q] (precedes ys) (u+v+1) := by
    simpa using Batch.cons (Exec.seq result scan) Batch.nil
  let b := (SelectBits.query q).length
  refine ⟨precedes ys,t + (21*b+9) + 1 + (pack [SelectBits.query q]).length + (u+v+1) + 1,
    ⟨[SelectBits.query q],_,_,produce,batch,rfl⟩,
    (extract (width fw) r perm best).trans (dedup f),?_⟩
  let x := SingleTime.input SelectBits.sat f
  let e := 2^((d-1)*arity f/d)
  have positive : 0 < e := Nat.pow_pos (by decide)
  have nle : arity f ≤ x := Nat.le_add_right ..
  have ble : b ≤ len.atN x := Nat.le_trans (output_size emit)
    (Nat.add_le_add (Nat.le_add_left ..) time)
  have qle : q.tests.length + (SelectBits.query q).length ≤ scale.atN x :=
    Nat.add_le_add (Nat.le_trans (tests_le q) ble) ble
  have rate : 2^((d-1)*q.tests.length/d) ≤ (overhead c).atN x * e := by
    rw [overhead_eq]
    exact Nat.le_trans (tight_rate hd nBound)
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.add_le_add_right nle _) c))
  have cost : u ≤ runCost.atN x * e := by
    change u ≤ w.atN (scale.atN x) * (overhead c).atN x * e
    rw [Nat.mul_assoc]
    exact Nat.le_trans price (Nat.mul_le_mul (w.mono qle) rate)
  rw [SelectBits.pack_length]
  exact charges positive time ble cost (output_size result) scanBound

theorem no_faster_order (hard : SETH SelectBits.sat) (built : Built) (d : Nat) (hd : d ≥ 2) :
    ∃ degree, ¬FastOrderRate SelectBits.query order degree d := by
  obtain ⟨k,slow⟩ := hard d hd
  obtain ⟨j,fast⟩ := transfer built k d hd
  exact ⟨j,fun h => slow (fast h)⟩

#print axioms pair_bound
#print axioms data_count
#print axioms precedes_sublist
#print axioms optimal_flag
#print axioms order_roundtrip
#print axioms order_size
#print axioms read_order
#print axioms extract
#print axioms transfer
#print axioms no_faster_order
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.SelectFlag
