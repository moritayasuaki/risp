import HandlerSCTSelectLookup
import HandlerSCTSelectBlocks
import HandlerSCTSelectTree

/-!
Construction of the marked forest as encoded BDDs. Its tag lists grow
exponentially in the number of tag variables. At every intermediate
step that number is bounded by the logarithmic allocation from the
pivot compilation.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Machine
open SingleSAT SingleTime SinglePivot SingleCosts SelectTag

variable {I : Type} {x : I → Bits} {f : I → CNF} {k : Nat}
  {m n : I → Nat} {v : I → Var} {vs : I → List Var}
  {t : I → Word} {ws : I → List Word} {test : I → Test}
  {tests : I → List Test} {d : I → BDD} {g : I → Gadget}

theorem Build.arity (a : Build x f) : Build x (fun i => SingleTime.arity (f i)) := by
  let op := fun (_ : I) (b : Nat) (l : Lit) => Nat.max b (l.1+1)
  have l := a.flat
  have start := Build.const x 0
  have lim := accum l start op l.size (by
    intro i b z mz
    have le := bits_mem mz
    rw [show op i b z = Nat.max b (z.1+1) from rfl,bits_nat,bits_nat]
    obtain ⟨n,q⟩ := z
    simp at le
    change Max.max b (n+1) ≤ _
    omega)
  refine l.foldl start op ?_ lim
  have st := Build.extra (y := fun j : (I × Nat) × Lit => x j.1.1)
    (Build.read fun j => (j.1.2,j.2))
  exact st.fst.max (st.snd.fst.add (Build.const _ 1))

theorem Build.demand (a : Build x f) (h : ∀ i, Width (f i) k) :
    Build x (fun i => SelectTag.demand (f i) k) := by
  have b := a.compile h
  have n := b.pairs.length
  have extra := ((Build.const x (k+2)).mul n).add (Build.const x 1)
  exact (n.add ((Build.const x 2).mul extra)).add b.offset.abs

theorem Build.pin (a : Build x n) : Build x (fun i => SelectTag.pin (n i)) :=
  (Build.const x 0).pair (a.pair (Build.const x false)).some

theorem Build.testIndex (a : Build x test) : Build x (fun i => index (test i)) := by
  refine (a.isSome.cond ((a.getD (Build.const x 0)).add (Build.const x 1))
    (Build.const x 0)).eq ?_
  intro i
  cases test i <;> rfl

theorem Build.testInput (a : Build x test) : Build x (fun i => SelectTag.input (test i)) :=
  (a.testIndex.add (Build.const x 1)).pair (Build.const x none)

private theorem rankOrder (f : CNF) :
    (testSet f).Pairwise (fun a b => index a ≤ index b) := by
  refine List.pairwise_cons.mpr ⟨fun _ _ => Nat.zero_le _,List.pairwise_map.mpr ?_⟩
  exact List.pairwise_lt_range.imp (fun h => Nat.succ_le_succ (Nat.le_of_lt h))

private theorem sorted_support (f : CNF) {l : List Test} (nd : l.Nodup) (sub : l ⊆ testSet f) :
    (testSet f).filter l.contains = sorted naming l := by
  have p : ((testSet f).filter l.contains).Perm l := by
    apply List.perm_iff_count.mpr
    intro a
    have e : a ∈ (testSet f).filter l.contains ↔ a ∈ l := by
      rw [List.mem_filter,List.contains_iff_mem]
      exact ⟨And.right,fun h => ⟨sub h,h⟩⟩
    have nd' : ((testSet f).filter l.contains).Nodup := (universe_nodup f).filter _
    simp only [nd'.count,nd.count,e]
  have q : (sorted naming l).Perm l := List.mergeSort_perm ..
  have r : (sorted naming l).Pairwise fun u v => index u ≤ index v := by
    have e := List.pairwise_mergeSort (le := fun a b => decide (index a ≤ index b))
      (by simp; intro a b c; omega) (by simp; intro a b; omega) l
    exact e.imp fun h => of_decide_eq_true h
  exact List.Perm.eq_of_pairwise (fun a b _ _ e q => naming.unique a b (Nat.le_antisymm e q))
    ((rankOrder f).filter l.contains) r (p.trans q.symm)

theorem Build.pins (start : Build x m) (len : Build x n) :
    Build x (fun i => SelectTag.pins (m i) (n i)) := by
  have elem := mapperEl x (fun i => List.range (n i))
  have base := start.outer (fun i => List.range (n i))
  refine (len.range.mapEach (g := fun i j => SelectTag.pin (m i + j))
    (Build.pin (Build.add base elem))).eq ?_
  suffices ∀ (a b : Nat), (List.range b).map (fun j => SelectTag.pin (a+j)) =
      SelectTag.pins a b from fun _ => this _ _
  intro a b
  induction b generalizing a with
  | zero => rfl
  | succ b ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,SelectTag.pins,← ih]
    simp [Function.comp_def,Nat.add_assoc,Nat.add_comm 1]

theorem Build.tagTests (a : Build x f) (h : ∀ i, Width (f i) k) :
    Build x (fun i => SelectTag.tagTests (f i) k) :=
  (Build.const x 0).pins ((a.demand h).log2.add (Build.const x 1))

theorem Build.testSet (a : Build x f) : Build x (fun i => SinglePivot.testSet (f i)) :=
  (Build.const x none).cons (a.arity.range.map (u := Option.some)
    ((Build.read (fun n : Nat => n)).some))

/-- The finite universe is already sorted by index. Filtering it gives the
same order as the original merge sort on any duplicate-free support. -/
theorem Build.labs (a : Build x f) (b : Build x tests)
    (nd : ∀ i, (tests i).Nodup) (sub : ∀ i, tests i ⊆ SinglePivot.testSet (f i)) :
    Build x (fun i => SelectTag.labs naming (tests i)) := by
  have sel := a.testSet.filterEach (p := fun i t => (tests i).contains t)
    (Build.contains (b.outer _) (mapperEl _ _))
  have eq := sel.eq (u := fun i => sorted naming (tests i))
    (fun i => sorted_support (f i) (nd i) (sub i))
  exact eq.map (u := SelectTag.input) ((Build.read (fun t : Test => t)).testInput)

theorem Build.dataTests (a : Build x f) : Build x (fun i => SelectTag.dataTests (f i)) :=
  a.labs a.testSet (fun _ => universe_nodup _) (fun _ => List.Subset.refl _)

theorem Build.tagged_xs (a : Build x f) (h : ∀ i, Width (f i) k) :
    Build x (fun i => (tagged (h i)).xs) := (a.tagTests h).append a.dataTests

private theorem list_cost {α : Type} [Wire α] (xs : List α) (n : Nat)
    (h : ∀ a ∈ xs, (bits a).length ≤ n) :
    (bits xs).length ≤ (2*n+1)*xs.length := by
  induction xs with
  | nil => simp
  | cons a as ih =>
    have s := h a List.mem_cons_self
    have q := ih (fun v m => h v (List.mem_cons_of_mem a m))
    rw [bits_cons,frame_length,List.length_cons,Nat.mul_succ]
    omega

private theorem word_cost {t : Word} {xs : List Var} (sub : (keys t).Sublist xs) :
    (bits t).length ≤ (2*(2*(bits xs).length+2)+1)*(bits xs).length := by
  have le : t.length ≤ (bits xs).length := by
    have h := sub.length_le
    rw [keys,List.length_map] at h
    exact Nat.le_trans h (length_le _)
  refine Nat.le_trans (list_cost t _ ?_) (Nat.mul_le_mul_left _ le)
  rintro ⟨v,b⟩ m
  have mv : v ∈ xs := sub.subset (List.mem_map_of_mem (f := Prod.fst) m)
  have := bits_mem mv
  simp
  omega

private def extend (skip : Bool) (ts : List Word) (v : Var) :=
  if skip then ts ++ twice v ts else twice v ts

private def generate (skip : Bool) (ts : List Var) :=
  if skip then partials ts else words ts

private theorem generate_eq (skip : Bool) (xs : List Var) :
    xs.foldr (fun v ws => extend skip ws v) [[]] = generate skip xs := by
  induction xs with
  | nil => cases skip <;> rfl
  | cons v vs ih =>
    rw [List.foldr_cons,ih]
    cases skip <;> rfl

private theorem generate_cost (skip : Bool) {xs ts : List Var} (sub : xs.Sublist ts) :
    (bits (generate skip xs)).length ≤
      (2*((2*(2*(bits ts).length+2)+1)*(bits ts).length)+1)*3^ts.length := by
  have lim : (generate skip xs).length ≤ 3^ts.length := by
    refine Nat.le_trans ?_ (Nat.pow_le_pow_right (by decide : 0 < 3) sub.length_le)
    cases skip
    · simpa [generate,words_length] using Nat.pow_le_pow_left (by decide : 2 ≤ 3) xs.length
    · simp [generate,partials_length]
  apply Nat.le_trans _ (Nat.mul_le_mul_left _ lim)
  refine list_cost _ _ (fun t m => word_cost ?_)
  apply List.Sublist.trans _ sub
  cases skip
  · rw [word_keys (show t ∈ words xs from m)]
    exact List.Sublist.refl _
  · exact partial_iff.mp m

private theorem twice_run (a : Build x ws) (b : Build x v) :
    Build x (fun i => twice (v i) (ws i)) := by
  have signs (q : Bool) := a.mapEach (g := fun i u => (v i,q)::u)
    (Build.cons ((Build.pair b (Build.const x q)).outer ws) (mapperEl x ws))
  exact (signs false).append (signs true)

private theorem generate_run (skip : Bool) (a : Build x vs)
    (lim : Small x (fun i => 3^(vs i).length)) :
    Build x (fun i => generate skip (vs i)) := by
  have width := a.size
  have two := Small.const x 2
  have one := Small.const x 1
  have word := ((two.mul ((two.mul width).add two)).add one).mul width
  obtain ⟨p,bound⟩ := ((two.mul word).add one).mul lim
  have start := Build.const x ([[]] : List Word)
  refine Build.eq (a.reverse.foldl start (fun _ => extend skip) ?_ ?_) ?_
  · have pair := Build.extra (y := fun j : (I × List Word) × Var => x j.1.1)
      (Build.read fun j => (j.1.2,j.2))
    have r := twice_run pair.fst pair.snd
    cases skip
    · exact r
    · exact pair.fst.append r
  · refine ⟨p,fun i u v e => ?_⟩
    have sub : u.reverse.Sublist (vs i) := by
      have h := congrArg List.reverse e
      rw [List.reverse_reverse,List.reverse_append] at h
      rw [h]
      exact List.sublist_append_right ..
    have cost := Nat.le_trans (generate_cost skip sub) (bound i)
    rwa [← generate_eq,List.foldr_reverse] at cost
  intro i
  rw [List.foldl_reverse,generate_eq]

private theorem small_tags (a : Build x f) (h : ∀ i, Width (f i) k) :
    Small x (fun i => 3^(tagTests (f i) k).length) := by
  have d : Small x (fun i => demand (f i) k) := by
    simpa only [bits_nat] using (a.demand h).size
  have twice := (Small.const x 2).mul d
  refine (twice.mul twice).mono ?_
  intro i
  let m := demand (f i) k
  have pos : m ≠ 0 := by unfold m demand; omega
  have width : 2^(m.log2+1) ≤ 2*m := by
    rw [Nat.pow_succ,Nat.mul_comm 2]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le pos)
  rw [tagTests,pins_length]
  refine Nat.le_trans ?_ (Nat.mul_le_mul width width)
  rw [← Nat.pow_two,← Nat.pow_mul,Nat.mul_comm _ 2,Nat.pow_mul]
  exact Nat.pow_le_pow_left (by decide) _

theorem Build.tagWords (a : Build x f) (h : ∀ i, Width (f i) k) :
    Build x (fun i => words (SelectTag.tagTests (f i) k)) :=
  generate_run false (a.tagTests h) (small_tags a h)

theorem Build.tagPartials (a : Build x f) (h : ∀ i, Width (f i) k) :
    Build x (fun i => partials (SelectTag.tagTests (f i) k)) :=
  generate_run true (a.tagTests h) (small_tags a h)

private theorem same_leaf {d : BDD} {b : Bool} (e : bits d = bits (.leaf b : BDD)) :
    d = .leaf b := by
  cases d with
  | leaf a => exact tree_inj trivial trivial e
  | node v l r s =>
    have len := congrArg List.length e
    rw [bits_node,bits_leaf] at len
    omega

private theorem leaf_test (a : Build x d) (b : Bool) :
    Build x (fun i => decide (d i = .leaf b)) := by
  refine (a.equal (Build.const x (BDD.leaf b))).eq ?_
  intro i
  rw [Bool.eq_iff_iff,beq_iff_eq,decide_eq_true_eq]
  exact ⟨same_leaf,congrArg bits⟩

private theorem decision (a : Build x d) :
    Build x (fun i => (Matching.label (d i)).isSome) := by
  refine ((leaf_test a false).or (leaf_test a true)).not.eq ?_
  intro i
  cases d i with
  | leaf b => cases b <;> rfl
  | node => rfl

private theorem sign_run {q : I → Bool} (a : Build x v) (b : Build x q) (u : Build x d) :
    Build x (fun i => sign (v i) (q i) (d i)) := by
  have reject := Build.const x (BDD.leaf false)
  have yes := a.node reject u
  have no := a.node u reject
  refine ((leaf_test u false).cond reject (b.cond yes no)).eq ?_
  intro i
  by_cases e : d i = .leaf false
  · simp [e,sign,mk]
  cases q i <;> simp [sign,mk,e,Ne.symm e]

private theorem sign_cost (v : Var) (q : Bool) (d : BDD) :
    (bits (sign v q d)).length ≤ (bits d).length + (4*(bits v).length+14) := by
  by_cases e : d = .leaf false
  · simp [sign,mk,e]
  cases q <;> simp [sign,mk,e,Ne.symm e] <;> omega

/-- Inserting a test adds only a single node and a rejecting leaf. -/
theorem Build.mark (a : Build x t) (b : Build x d) :
    Build x (fun i => SelectTag.mark (t i) (d i)) := by
  let op := fun (_ : I) (d : BDD) (z : Var × Bool) => sign z.1 z.2 d
  have cap := ((Small.const x 4).mul a.size).add (Small.const x 14)
  have lim := accum a.reverse b op cap (by
    intro i d z mz
    have le := bits_mem (List.mem_reverse.mp mz)
    obtain ⟨v,q⟩ := z
    rw [bits_pair,frame_length,bits_bool,List.length_cons,List.length_nil] at le
    exact Nat.le_trans (sign_cost v q d) (Nat.add_le_add_left (by omega) _))
  refine (a.reverse.foldl b op ?_ lim).eq ?_
  · have arg := Build.extra (y := fun j : (I × BDD) × Var × Bool => x j.1.1)
      (Build.read fun j => (j.1.2,j.2))
    exact sign_run arg.snd.fst arg.snd.snd arg.fst
  intro i
  rw [List.foldl_reverse]
  induction t i with
  | nil => rfl
  | cons z ts ih =>
    obtain ⟨v,q⟩ := z
    rw [List.foldr_cons,ih]
    rfl

theorem Build.chain (a : Build x vs) :
    Build x (fun i => Barrier.chain true (vs i)) := by
  have signed := a.map (u := fun v => (v,true))
    ((Build.read (fun v : Var => v)).pair (Build.const _ true))
  refine (signed.mark (Build.const x (.leaf true))).eq ?_
  intro i
  induction vs i with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons,SelectTag.mark,ih]
    rfl

theorem Build.atom (a : Build x v) : Build x (fun i => Barrier.atom (v i)) :=
  (a.cons (Build.const x [])).chain

theorem Build.payload (a : Build x f) (b : Build x g) (h : ∀ i, Width (f i) k)
    (m : ∀ i, g i ∈ (SinglePivot.compile (f i)).pairs) :
    Build x (fun i => SelectTag.payload (g i)) := by
  have labels := a.labs b.support (fun i => ((compile_bounds (h i)).2 (g i) (m i)).2.1)
    (fun i => compile_support (m i))
  exact labels.chain.cons (b.last.testInput.atom.cons (Build.const x []))

variable {gs : I → List Group}

theorem Build.markerBank (a : Build x f) (h : ∀ i, Width (f i) k) :
    Build x (fun i => only (SelectTag.tagTests (f i) k)) := by
  have all := (a.tagPartials h).map (u := fun t => SelectTag.mark t (.leaf true))
    ((Build.read (fun t : Word => t)).mark (Build.const _ (BDD.leaf true)))
  have selected := all.filterEach (p := fun _ d => (Matching.label d).isSome)
    (decision (mapperEl _ _))
  refine selected.eraseReduced ?_
  intro i d m
  exact (markers (SelectTag.demand (f i) k).log2).red d (List.mem_eraseDups.mpr m)

theorem Build.blocks (a : Build x gs) :
    Build x (fun i => SelectTag.blocks (gs i)) := by
  have p := mapperEl x gs
  refine a.flatMapEach (p := fun _ g => g.2.map (SelectTag.mark g.1)) ?_
  have ts := Build.fst p
  have ds := Build.snd p
  exact ds.mapEach (g := fun j => SelectTag.mark j.val.2.1)
    (Build.mark (ts.outer _) (mapperEl
      (fun j : Member gs => frame (x j.val.1) (bits j.val.2))
      (fun j => j.val.2.2)))

theorem Build.guards (a : Build x ws) (b : Build x vs) :
    Build x (fun i => SelectTag.guards (ws i) (vs i)) := by
  have atoms := b.map (u := Barrier.atom) ((Build.read (fun v : Var => v)).atom)
  exact a.mapEach (g := fun i t => (t,(vs i).map Barrier.atom))
    (Build.pair (mapperEl x ws) (atoms.outer ws))

local instance : Inhabited Gadget := ⟨⟨none,[]⟩⟩

theorem Build.front (a : Build x f) (h : ∀ i, Width (f i) k) :
    Build x (fun i => SelectTag.front (SelectTag.tagTests (f i) k) (f i)) := by
  have ps := (a.compile h).pairs
  exact ((a.tagWords h).take ps.length).zip ps

theorem Build.spares (a : Build x f) (h : ∀ i, Width (f i) k) :
    Build x (fun i => SelectTag.spares (SelectTag.tagTests (f i) k) (f i)) :=
  (a.tagWords h).drop (a.compile h).pairs.length

theorem Build.pile (a : Build x f) (h : ∀ i, Width (f i) k) :
    Build x (fun i => SelectTag.pile (SelectTag.tagTests (f i) k) (f i)) := by
  let fs := fun i => SelectTag.front (SelectTag.tagTests (f i) k) (f i)
  have items := mapperEl x fs
  have data := Build.payload (a.outer fs) (Build.snd items) (fun j => h j.val.1)
    (fun j => (List.of_mem_zip j.property).2)
  have head := (a.front h).mapEach (g := fun _ t => (t.1,SelectTag.payload t.2))
    (Build.pair (Build.fst items) data)
  exact head.append ((a.spares h).guards a.dataTests)

/-- A polynomial-time stack program for the entire marked forest.
Only reduced diagrams are deduplicated by their structural encoding. -/
theorem Build.tagged_ds (a : Build x f) (h : ∀ i, Width (f i) k) :
    Build x (fun i => (tagged (h i)).ds) := by
  have raw := (a.markerBank h).append (a.pile h).blocks
  refine raw.eraseReduced ?_
  intro i d m
  exact (tagged (h i)).live.red d (List.mem_eraseDups.mpr m)

theorem Build.tagged_base (a : Build x f) (h : ∀ i, Width (f i) k) :
    Build x (fun i => (tagged (h i)).base) :=
  (a.markerBank h).length.add ((a.spares h).length.mul a.dataTests.length)

theorem Build.tagged_spare (a : Build x f) (h : ∀ i, Width (f i) k) :
    Build x (fun i => (tagged (h i)).spare) := (a.spares h).length

/-- Parse raw input and emit the exact tagged trees and the storage
order. No test for satisfiability or permutation optimization is used. -/
theorem forest_time (k : Nat) :
    ∃ program : Code, ∃ p : Poly, ∀ (f : CNF) (h : Width f k),
      ∃ t, Run program (SelectBits.sat f) (bits ((tagged h).ds,(tagged h).xs)) t ∧
        t ≤ p.atN (SelectBits.sat f).length := by
  let inputs := {f : CNF // Width f k}
  have parser := parse_sat (fun i : inputs => i.val)
  have width (i : inputs) : Width i.val k := i.property
  obtain ⟨program,p,run⟩ := (parser.tagged_ds width).pair (parser.tagged_xs width)
  exact ⟨program,p,fun f h => run ⟨f,h⟩⟩

#print axioms Build.tagged_ds
#print axioms Build.tagged_xs
#print axioms forest_time
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Machine
