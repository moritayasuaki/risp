import HandlerSCTSelectInstance
import HandlerSCTDPBound

/-!
Bounds on the selector construction in units of seed/message checks,
list entries, subset visits, and cofactor cache entries. These are
combinatorial counts. A bit-machine simulation must also implement the
list operations, table lookups, and each seed/message check.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Work
open SingleSAT SingleTime SelectFlag SelectTag
variable {ds : List BDD} {xs : List Var}

private theorem node_bound (v : Var) (l r : BDD) :
    count [ROBDD.mk v l r] ≤ count [l] + count [r] + 1 := by
  unfold ROBDD.mk
  split
  · omega
  next no =>
    let t := BDD.node v l r (nodeHash v l r)
    have incl : nodes [t] ⊆ t :: (nodes [l] ++ nodes [r]) := by
      intro x m
      obtain ⟨y,hy,reach⟩ := mem_nodes.mp m
      obtain rfl := List.mem_singleton.mp hy
      rcases reach with hit|hit|hit
      · exact List.mem_cons.mpr (.inl hit)
      · exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inl
          (mem_nodes.mpr ⟨_,List.mem_cons_self,hit⟩))))
      exact List.mem_cons.mpr (.inr (List.mem_append.mpr (.inr
        (mem_nodes.mpr ⟨_,List.mem_cons_self,hit⟩))))
    simpa only [List.length_cons,List.length_append,nodes_length] using
      size_le (nodes_nodup _) incl

private theorem tree_bound (f : Fn) (xs : List Var) (a : Env) :
    count [Bank.tree f xs a] + 1 ≤ 2^xs.length := by
  induction xs generalizing a with
  | nil => exact Nat.le_refl 1
  | cons v vs ih =>
    rw [Bank.tree,List.length_cons,Nat.pow_succ,Nat.mul_two]
    have l := ih (assign a v false)
    have r := ih (assign a v true)
    have t := node_bound v (Bank.tree f vs (assign a v false)) (Bank.tree f vs (assign a v true))
    omega

private theorem width_bound (ds : List BDD) (us : List Var) :
    (Space.finish ds us).length ≤ 2^us.length * ds.length := by
  induction us generalizing ds with
  | nil => simp [Space.finish]
  | cons v vs ih =>
    rw [Space.finish,List.length_cons,Nat.pow_succ,Nat.mul_assoc]
    exact Nat.le_trans (ih _) (Nat.mul_le_mul_left _ (Space.step_double ds v))

def cacheEntries (v : Var) (rs : List BDD) : Nat :=
  (rs.map fun d => (splitAt v d ∅).2.size).sum

private theorem cache_bound (v : Var) (rs : List BDD) {m : Nat}
    (small : ∀ d ∈ rs, count [d] ≤ m) : cacheEntries v rs ≤ rs.length * m := by
  induction rs with
  | nil => simp [cacheEntries]
  | cons r rs ih =>
    rw [cacheEntries,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add (ih (fun _ mem => small _ (List.mem_cons_of_mem _ mem)))
      (Nat.le_trans (Space.cofactor_cache v r) (small _ List.mem_cons_self))

/-- A subset can be reached in any order. A complete step tries both
cofactors for each residual, sharing the split cache within each root. -/
theorem subset_bound (a : Bank.Storage ds xs) (us : List Var) (len : us.length ≤ a.τ.length)
    (v : Var) :
    let es := Space.finish [Bank.baseTree ds a.τ] us
    let m := 2^a.τ.length
    es.length ≤ m ∧ count es ≤ m*m ∧ cacheEntries v es ≤ m*m ∧
      count (problem.step es v).2 ≤ 2*(m*m) := by
  intro es m
  have red : Reduced (Bank.baseTree ds a.τ) := (Bank.tree_ok _ a.order _).1
  have cap : count [Bank.baseTree ds a.τ] ≤ m := Nat.le_of_succ_le (tree_bound ..)
  have init : Space.Small m [Bank.baseTree ds a.τ] := by
    constructor <;> intro d mem <;> obtain rfl := List.mem_singleton.mp mem
    · exact red
    exact cap
  have small : Space.Small m es := init.finish us
  have width : es.length ≤ m := by
    have w := width_bound [Bank.baseTree ds a.τ] us
    rw [List.length_singleton,Nat.mul_one] at w
    exact Nat.le_trans w (Nat.pow_le_pow_right (by decide) len)
  refine ⟨width,Nat.le_trans small.forest (Nat.mul_le_mul_right _ width),
    Nat.le_trans (cache_bound v es small.2) (Nat.mul_le_mul_right _ width),?_⟩
  rw [← Nat.mul_assoc]
  exact Nat.le_trans (small.step v).forest (Nat.mul_le_mul_right _
    (Nat.le_trans (Space.step_double es v) (Nat.mul_le_mul_left _ width)))

structure Counts where
  trials : Nat
  words : Nat
  labels : Nat
  cube : Nat
  visits : Nat
  header : Nat
  forest : Nat

def counts (a : Bank.Storage ds xs) : Counts :=
  let r := DP.solve [Bank.baseTree ds a.τ] a.τ
  ⟨SelectCode.trials (Bank.scale ds),a.bank.words.length,a.bank.labels.length,
    2^a.τ.length,r.expanded + r.hits + r.pruned,2^a.pre.length,count ds + 1⟩

/-- Allow regeneration of every word (including seed search) at
every guard or header assignment. For each DP visit allow one full
residual split, and for each header assignment a scan of the label
array plus one restriction per prefix bit. -/
def Counts.aggregate (c : Counts) :=
  (c.cube + c.header) * (c.words * (c.trials + 1) + 1) +
  c.visits * (c.cube*c.cube + 1) + c.header * (c.labels + c.header*c.forest)

structure Below (c b : Counts) : Prop where
  trials : c.trials ≤ b.trials
  words : c.words ≤ b.words
  labels : c.labels ≤ b.labels
  cube : c.cube ≤ b.cube
  visits : c.visits ≤ b.visits
  header : c.header ≤ b.header
  forest : c.forest ≤ b.forest

theorem Below.aggregate {c b : Counts} (h : Below c b) : c.aggregate ≤ b.aggregate :=
  Nat.add_le_add (Nat.add_le_add
    (Nat.mul_le_mul (Nat.add_le_add h.cube h.header)
      (Nat.add_le_add_right (Nat.mul_le_mul h.words (Nat.add_le_add_right h.trials 1)) 1))
    (Nat.mul_le_mul h.visits (Nat.add_le_add_right (Nat.mul_le_mul h.cube h.cube) 1)))
    (Nat.mul_le_mul h.header (Nat.add_le_add h.labels (Nat.mul_le_mul h.header h.forest)))


def limits (x y : Nat) : Counts :=
  let b := 128*x
  let u := b^8192
  ⟨2*b^16384,b^256,b,u,1+u*u,y,x⟩

private theorem seed_mono {a b c e : Nat} (h : a ≤ 2*b^e) (s : b ≤ c) :
    a ≤ 2*c^e := Nat.le_trans h (Nat.mul_le_mul_left 2 (Nat.pow_le_pow_left s e))

theorem storage_bound (a : Bank.Storage ds xs) {x y : Nat}
    (cap : count ds + ds.length + 1 ≤ x) (prefixes : 2^a.pre.length ≤ y) :
    Below (counts a) (limits x y) := by
  have l := a.ready.2.1
  obtain ⟨guard,words,labels,seeds⟩ := l.size_bounds
  rw [l.size,← a.len] at guard
  have scale := Nat.mul_le_mul_left 128 cap
  have g := Nat.le_trans guard (Nat.pow_le_pow_left scale 8192)
  have t := seed_mono seeds scale
  have w := Nat.le_trans words (Nat.pow_le_pow_left scale 256)
  have j := Nat.le_trans labels scale
  have n : count ds + 1 ≤ x := by omega
  constructor <;> simp only [counts,limits]
  · exact t
  · exact w
  · exact j
  · exact g
  case header => exact prefixes
  case forest => exact n
  obtain ⟨expand,visit⟩ := DP.solve_bound [Bank.baseTree ds a.τ] a.τ
  have variables := Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self (n := a.τ.length))) g
  have visits := Nat.le_trans visit (Nat.add_le_add_left (Nat.mul_le_mul variables (Nat.le_trans expand g)) 1)
  exact visits

/-- The three parameters depend only on clause width. In particular the
large fixed exponents in `limits` do not depend on the SAT instance. -/
def estimate (c d e n : Nat) : Counts :=
  limits ((n+2)^d) ((n+c*(n+2)+2)^e)

theorem polynomial (k : Nat) :
    ∃ c d e, ∀ (f : CNF) (h : Width f k),
      Below (counts (instanceOf h)) (estimate c d e (arity f)) := by
  obtain ⟨d,forest⟩ := boosted_budget k
  obtain ⟨c,e,header⟩ := final_bounds k
  refine ⟨c,d,e,?_⟩
  intro f h
  apply storage_bound _ (forest f h)
  obtain ⟨len,space⟩ := header f h
  have headerSize : (instanceOf h).pre.length =
      1 + ((demand (boost f.eraseDups) (k+2)).log2 + 1) +
        8192 * Bank.scale (boosted h).ds := store_len _
  rw [headerSize]
  have le := Nat.le_trans len (Nat.add_le_add_left (Nat.mul_le_mul_left c (Nat.log2_le_self _)) _)
  exact Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) space)
    (Nat.pow_le_pow_left (Nat.add_le_add_right le _) _)


def aggregatePoly (c d e : Nat) : Poly :=
  let n := Poly.add .arg (.num 2)
  let x := powPoly n d
  let y := powPoly (.add (.add .arg (.mul (.num c) n)) (.num 2)) e
  let b := Poly.mul (.num 128) x
  let trials := Poly.mul (.num 2) (powPoly b 16384)
  let words := powPoly b 256
  let u := powPoly b 8192
  let uv := Poly.mul u u
  let visits := Poly.add (.num 1) uv
  let scan := Poly.mul (.add u y) (.add (.mul words (.add trials (.num 1))) (.num 1))
  let dp := Poly.mul visits (.add uv (.num 1))
  .add (.add scan dp) (.mul y (.add b (.mul y x)))

theorem aggregate_eq (c d e n : Nat) :
    (aggregatePoly c d e).atN n = (estimate c d e n).aggregate := by
  simp only [aggregatePoly,Poly.atN,powPoly_eq,estimate,limits,Counts.aggregate]

theorem aggregate_bound (k : Nat) :
    ∃ p : Poly, ∀ (f : CNF) (h : Width f k),
      (counts (instanceOf h)).aggregate ≤ p.atN (arity f) := by
  obtain ⟨c,d,e,bound⟩ := polynomial k
  refine ⟨aggregatePoly c d e,?_⟩
  intro f h
  rw [aggregate_eq]
  exact (bound f h).aggregate

#print axioms subset_bound
#print axioms aggregate_bound
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Work
