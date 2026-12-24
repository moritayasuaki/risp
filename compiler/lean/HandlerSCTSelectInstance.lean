import HandlerSCTSelectStore
import HandlerSCTSelectBitsBoost

/-! A concrete, parameter-preserving reduction. Proofs of optimality
and compactness do not participate in computation of the query. -/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector
open SingleSAT SingleTime SelectFlag SelectTag
variable {f : CNF} {k : Nat}

/-- The guard optimum is used in the proof, not stored in the query. -/
noncomputable def marked (h : Width f k) : Marked f.eraseDups k where
  tags := boosted h
  single := (instanceOf h).linked.wrap
  names := ⟨(instanceOf h).contains _ (boosted_names h).1,
    (instanceOf h).contains _ (boosted_names h).2⟩
  tagOrder := boosted_tracks h
  rootOrder := (instanceOf h).linked.track (boosted_names h)

theorem solves (h : Width f k) {ys : List Var} (p : ys.Perm (instanceOf h).query.tests)
    (best : ∀ zs, zs.Perm (instanceOf h).query.tests →
      problem.cost [(instanceOf h).query.root] ys ≤ problem.cost [(instanceOf h).query.root] zs) :
    precedes ys = true ↔ Sat f :=
  (SelectFlag.extract (SingleCompose.width h) (marked h) p best).trans (SingleCompose.dedup f)

def encode (h : Width f k) : Bits := SelectBits.query (instanceOf h).query

theorem wire (h : Width f k) : SelectBits.decode (encode h) =
    ((instanceOf h).query.root,(instanceOf h).query.tests,0) :=
  SelectBits.roundtrip _

def powPoly (p : Poly) : Nat → Poly
  | 0 => .num 1
  | d+1 => .mul (powPoly p d) p

theorem powPoly_eq (p : Poly) (d n : Nat) : (powPoly p d).atN n = (p.atN n)^d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [powPoly,Poly.atN,ih,Nat.pow_succ]

def wireBound (c d : Nat) : Poly :=
  let n := Poly.add .arg (.mul (.num c) (.add .arg (.num 2)))
  let m := powPoly (.add n (.num 2)) d
  let a := Poly.add (.mul (.num 2) n) (.num 5)
  let b := Poly.add (.add n (.mul (.num 2) m)) (.num 8)
  .add (.add (.add (.mul a n) (.mul b m)) (.mul (.num 2) m)) (.num 6)

theorem wireBound_eq (c d x : Nat) :
    (wireBound c d).atN x = SelectBits.sizeBound (x + c*(x+2)) ((x + c*(x+2)+2)^d) := by
  simp only [wireBound,Poly.atN,powPoly_eq,SelectBits.sizeBound]

/-- A fixed polynomial bounds the raw DAG bit string at each clause width. -/
theorem bit_length (k : Nat) :
    ∃ p : Poly, ∀ (f : CNF) (h : Width f k), (encode h).length ≤ p.atN (arity f) := by
  obtain ⟨c,d,small⟩ := compact k
  refine ⟨wireBound c d,?_⟩
  intro f h
  obtain ⟨n,m⟩ := small f h
  have bound := Nat.le_trans n (Nat.add_le_add_left (Nat.mul_le_mul_left c (Nat.log2_le_self _)) _)
  rw [wireBound_eq]
  exact Nat.le_trans (SelectBits.compact_size _ (dense _) m)
    (SelectBits.size_mono bound (Nat.pow_le_pow_left (Nat.add_le_add_right bound _) _))


/-- The remaining implementation obligation. Both the input and output
are specific bit strings. There is no choice of graph, order, degree,
test bound or decoding procedure in this predicate. -/
def EncoderTime : Prop :=
  ∀ k, ∃ (program : Code) (p : Poly), ∀ (f : CNF) (h : Width f k),
    ∃ t, Run program (SelectBits.sat f) (encode h) t ∧
      t ≤ p.atN (SingleTime.input SelectBits.sat f)

theorem built (time : EncoderTime) : Built := by
  intro k
  obtain ⟨producer,p,run⟩ := time k
  obtain ⟨c,d,small⟩ := compact k
  refine ⟨d,c,producer,p,?_⟩
  intro f h
  obtain ⟨t,e,le⟩ := run f h
  obtain ⟨n,m⟩ := small f h
  exact ⟨marked h,t,e,m,n,le⟩

theorem lower_bound (hard : SETH SelectBits.sat) (time : EncoderTime) (d : Nat) (hd : d ≥ 2) :
    ∃ degree, ¬FastOrderRate SelectBits.query SelectFlag.order degree d :=
  SelectFlag.no_faster_order hard (built time) d hd

#print axioms solves
#print axioms wire
#print axioms bit_length
#print axioms built
#print axioms lower_bound
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector
