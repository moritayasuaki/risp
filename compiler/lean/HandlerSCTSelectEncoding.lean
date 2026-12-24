import HandlerSCTSelectInstance
import HandlerSCTSelectBitsDedup

/-! Charge normalization on raw bits separately from the production
of the marked graph. No certificate or advice accompanies the input. -/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector
open SingleTime SingleSAT SelectFlag SelectTag SelectBits

/-- Even structurally comparing subtrees of the constructed input need
not inspect a tree of superpolynomial size. For arbitrary DAGs a bound on
the number of distinct nodes alone would not give this conclusion. -/
theorem tree_size (k : Nat) :
    ∃ p : Poly, ∀ (f : CNF) (h : Width f k),
      weight (instanceOf h).query.root + 1 ≤ p.atN (arity f) := by
  obtain ⟨c,d,lim⟩ := final_bounds k
  let n := Poly.add .arg (.mul (.num c) (.add .arg (.num 2)))
  refine ⟨.mul (powPoly (.add n (.num 2)) d) (.add n (.num (k+4))),?_⟩
  intro f h
  obtain ⟨len,cap⟩ := lim f h
  have g := boost_width (SingleCompose.width h)
  have tree := Bank.root_weight (store g).bank (tagged g).live (store g).z (store g).pre
    (tagged_weight g)
  rw [store_len] at tree
  have test : testCount h ≤ n.atN (arity f) :=
    Nat.le_trans len (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.log2_le_self _)) _)
  apply Nat.le_trans tree
  apply Nat.mul_le_mul
  · rw [powPoly_eq]
    apply Nat.le_trans _ (Nat.pow_le_pow_left (Nat.add_le_add_right test 2) d)
    exact Nat.le_trans (Nat.le_add_right _ _) cap
  · change _ ≤ n.atN (arity f) + (k+4)
    simp only [testCount] at test
    omega

/-- Count one comparison for each actual table probe in the serializer.
Charge each comparison enough constructor visits to traverse both argument
trees in full. A binary tree with w internal nodes has 2*w+1 constructors.
The trailing term charges each emitted bit once. This is a structural
bound, separate from the step count in SingleTime.Exec. -/
def tableWork (q : PolyQuery) : Nat :=
  (indexed q).2 * (4 * weight q.root + 2) + (query q).length

theorem table_bound (k : Nat) :
    ∃ p : Poly, ∀ (f : CNF) (h : Width f k),
      tableWork (instanceOf h).query ≤ p.atN (arity f) := by
  obtain ⟨x,w⟩ := tree_size k
  obtain ⟨y,b⟩ := bit_length k
  let visits := Poly.add (.mul (.num 4) x) (.num 2)
  let lookups := Poly.mul (.add (.add y (.mul (.num 4) x)) (.num 2)) x
  refine ⟨.add (.mul lookups visits) y,?_⟩
  intro f h
  let q := (instanceOf h).query
  have tree : weight q.root ≤ x.atN (arity f) := Nat.le_of_succ_le (w f h)
  have nodes := Nat.le_trans (count_le_weight _) tree
  have tests := Nat.le_trans (tests_le q) (b f h)
  have probes : (indexed q).2 ≤ lookups.atN (arity f) :=
    Nat.le_trans (indexed_comparisons q) (Nat.mul_le_mul
      (Nat.add_le_add_right (Nat.add_le_add tests (Nat.mul_le_mul_left _ nodes)) _) nodes)
  exact Nat.add_le_add
    (Nat.mul_le_mul probes (Nat.add_le_add_right (Nat.mul_le_mul_left 4 tree) 2)) (b f h)

/-- A total Lean specification of the missing graph program on raw bits.
Only valid marked inputs occur in the reduction. If the width check fails,
the empty string is returned and no selector is constructed. -/
def graphFormula (k : Nat) (g : CNF) : Bits :=
  if h : g.all (fun c => decide (c.length ≤ k+2)) = true then
    query (store (f := g) (k := k+2) (fun c m =>
      of_decide_eq_true (List.all_eq_true.mp h c m))).query
  else []

def graphBits (k : Nat) (input : Bits) := graphFormula k (readSAT input)

theorem graphBits_eq {f : CNF} {k : Nat} (h : Width f k) :
    graphBits k (sat (boost f.eraseDups)) = encode h := by
  have ok : (boost f.eraseDups).all (fun c => decide (c.length ≤ k+2)) = true :=
    List.all_eq_true.mpr fun _ m => decide_eq_true (boost_width (SingleCompose.width h) _ m)
  rw [graphBits,sat_roundtrip,graphFormula,dif_pos ok]
  rfl

/-- Complete bit-string transformation. Do not attempt to instantiate
the asymptotic code family as a small executable benchmark. -/
def reduceBits (k : Nat) (input : Bits) : Bits :=
  graphBits k (sat (boost (readSAT input).eraseDups))

theorem reduceBits_eq {f : CNF} {k : Nat} (h : Width f k) :
    reduceBits k (sat f) = encode h := by
  rw [reduceBits,sat_roundtrip,graphBits_eq h]

theorem bit_reduction {f : CNF} {k : Nat} (h : Width f k) :
    let q := (instanceOf h).query
    SelectBits.decode (reduceBits k (sat f)) = (q.root,q.tests,0) ∧
    ∀ ys, ys.Perm q.tests →
      (∀ zs, zs.Perm q.tests → problem.cost [q.root] ys ≤ problem.cost [q.root] zs) →
      ∃ b t, Run readOrder (SelectFlag.order q ys) [b] t ∧
        t ≤ 8*(SelectFlag.order q ys).length + 11 ∧ (b = true ↔ Sat f) := by
  intro q
  refine ⟨by rw [reduceBits_eq h]; exact wire h,?_⟩
  intro ys p best
  have m : pivot ∈ q.tests := (instanceOf h).contains _ (boosted_names h).1
  obtain ⟨t,run,le⟩ := read_order q ys (.inl (p.mem_iff.mpr m))
  exact ⟨_,t,run,le,solves h p best⟩

/-- Only the middle stage. The input has already been deduplicated and
marked. The target is a concrete string, not a freely chosen witness. -/
def GraphTime : Prop :=
  ∀ k, ∃ (machine : Code) (p : Poly), ∀ (f : CNF) (_h : Width f k),
    let input := sat (boost f.eraseDups)
    ∃ t, Run machine input (graphBits k input) t ∧
      t ≤ p.atN (SingleTime.input sat (boost f.eraseDups))

theorem encode_time (middle : GraphTime) : EncoderTime := by
  intro k
  obtain ⟨machine,p,e⟩ := middle k
  refine ⟨DedupMachine.after machine,DedupMachine.charge p,?_⟩
  intro f h
  have run := DedupMachine.after_run (e f h)
  rwa [graphBits_eq h] at run

theorem compact_order_of_graphTime (hard : SETH sat) (middle : GraphTime) (d : Nat) (hd : d ≥ 2) :
    ∃ degree, ¬FastOrderRate query SelectFlag.order degree d :=
  lower_bound hard (encode_time middle) d hd

#print axioms tree_size
#print axioms table_bound
#print axioms bit_reduction
#print axioms encode_time
#print axioms compact_order_of_graphTime
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector
