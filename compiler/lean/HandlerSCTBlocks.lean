import HandlerSCTAdditive
import HandlerSCTSymmetry
import HandlerSCTExchange
import HandlerSCTMatching
import HandlerSCTFour

/-!
Certify one order from small or symmetric projections. A block pays
only for decisions in excess of one per retained test. Two blocks can
use different assignments. Overlaps are charged at the maximum number
of blocks covering any one test. All trial orders are checked against
the original forest before use.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Blocks

open Additive

structure Piece where
  vars : List Var
  ones : List Var
  order : List Var
  bonus : Nat
  deriving Repr

def Piece.key (a : Piece) := (a.vars,a.ones)

/-- The balanced solver is used only when its whole work bound is
polynomial in the original support. A larger symmetric block needs
only mixed-cofactor comparisons. -/
def score (ds : List BDD) (xs block ones : List Var) : Piece :=
  let es := signed ds xs block ones
  let zs := support es
  let m := count es
  if m ≤ zs.length then ⟨block,ones,zs,0⟩
  else if Symmetry.check es zs then ⟨block,ones,zs,m-zs.length⟩
  else if 4^zs.length ≤ (xs.length+1)^2 then
    let a := Space.solve es zs
    ⟨block,ones,a.order,a.cost-zs.length⟩
  else ⟨block,ones,zs,0⟩

/-- Try the two constant assignments and a path towards each Boolean
result. A path can include both positive and negative literals. -/
def path (target : Bool) : Nat → BDD → List Var
  | 0, _ | _+1, .leaf _ => []
  | k+1, .node v l r _ =>
    if l == .leaf (!target) then v :: path target k r else path target k l

def masks (ds : List BDD) (xs : List Var) :=
  match (Matching.decisions ds).head? with
  | none => [[],xs]
  | some d => [[],xs,path false xs.length d,path true xs.length d]

def select (ds : List BDD) (xs block : List Var) : List (List Var) → Piece → Piece
  | [], a => a
  | m :: ms, a =>
    if m.isEmpty || m == a.ones then select ds xs block ms a
    else
      let b := score ds xs block m
      select ds xs block ms (if b.bonus > a.bonus then b else a)

def measure (ds : List BDD) (xs block : List Var) :=
  select ds xs block (masks ds xs) (score ds xs block [])

def width (gs : List (List Var × List Var)) : List Var → Nat
  | [] => 1
  | v :: vs => max (gs.countP (fun g => g.1.contains v)) (width gs vs)

def bound (xs : List Var) (ps : List Piece) :=
  let k := width (ps.map Piece.key) xs
  xs.length + ((ps.map Piece.bonus).sum + k - 1) / k

def trial (xs : List Var) (ps : List Piece) :=
  let chosen := (ps.flatMap Piece.order).eraseDups
  chosen ++ xs.filter (fun v => !chosen.contains v)

/-- A proposed list of blocks is untrusted. Check its prices, actual
multiplicity, permutation and full shared cost. -/
def verify (ds : List BDD) (xs : List Var) (blocks : List (List Var)) : Option Space.Result :=
  let ps := blocks.map (measure ds xs)
  let lo := bound xs ps
  let m := count ds
  if lo = m then some ⟨xs,m,0,0⟩
  else
    let order := trial xs ps
    if xs.length < lo ∧ order.isPerm xs ∧ Sparse.capped ds order m = lo then
      some ⟨order,lo,0,0⟩
    else none

/-- One nonconstant continuation suggests a boundary. Keep adjacent
interchangeable tests together, including the last two tests when a
symmetric residual has just one decision left. -/
def collectBlocks (ds : List BDD) (rev : List Var) : List Var → List (List Var)
  | [] => if rev.isEmpty then [] else [rev.reverse]
  | v :: vs =>
    let es := advance ds v
    let front := v :: rev
    let together := vs.head?.any (Exchange.check ds v)
    if (Matching.decisions es).length ≤ 1 && !together then
      front.reverse :: collectBlocks es [] vs
    else collectBlocks es front vs

def segments (ds : List BDD) (xs : List Var) := collectBlocks ds [] xs

def solve (ds : List BDD) (xs : List Var) :=
  verify ds xs (segments ds xs)

variable {ds : List BDD} {xs ys : List Var} {a : Space.Result}

def Valid (ds : List BDD) (xs : List Var) (a : Piece) :=
  ∀ ys : List Var, ys.Perm xs →
    let es := signed ds xs a.vars a.ones
    a.bonus ≤ problem.cost es (ys.filter (support es).contains) - (support es).length

theorem score_valid (h : Live ds xs) (block ones : List Var) :
    Valid ds xs (score ds xs block ones) := by
  intro ys p
  have live := signed_live h block ones
  have sorted := support_sorted (signed ds xs block ones)
  have perm := signed_perm h p block ones
  simp only [score]
  split
  · exact Nat.zero_le _
  split
  · rename_i ok
    exact Nat.sub_le_sub_right (Symmetry.optimal live sorted ok perm) _
  split
  · exact Nat.sub_le_sub_right ((Space.optimal live sorted).2.2 _ perm) _
  · exact Nat.zero_le _

theorem measure_valid (h : Live ds xs) (block : List Var) :
    Valid ds xs (measure ds xs block) := by
  suffices ∀ ms a, Valid ds xs a → Valid ds xs (select ds xs block ms a) from
    this _ _ (score_valid h block [])
  intro ms
  induction ms with
  | nil => exact fun _ ok => ok
  | cons m ms ih =>
    intro b valid
    rw [select]
    split
    · exact ih _ valid
    apply ih
    split
    · exact score_valid h block m
    · exact valid

theorem width_spec (gs : List (List Var × List Var)) (xs : List Var) :
    0 < width gs xs ∧ ∀ v ∈ xs, gs.countP (fun g => g.1.contains v) ≤ width gs xs := by
  induction xs with
  | nil => exact ⟨Nat.zero_lt_one,by simp⟩
  | cons v vs ih =>
    rw [width]
    refine ⟨Nat.lt_of_lt_of_le ih.1 (Nat.le_max_right ..),?_⟩
    intro w mem
    rcases List.mem_cons.mp mem with rfl|m
    · exact Nat.le_max_left ..
    · exact Nat.le_trans (ih.2 _ m) (Nat.le_max_right ..)

theorem lower (h : Live ds xs) (p : ys.Perm xs) (blocks : List (List Var)) :
    bound xs (blocks.map (measure ds xs)) ≤ problem.cost ds ys := by
  let ps := blocks.map (measure ds xs)
  obtain ⟨pos,all⟩ := width_spec (ps.map Piece.key) xs
  have le := signed_ceil h p (ps.map Piece.key) _ all pos
  refine Nat.le_trans (Nat.add_le_add_left (Nat.div_le_div_right
    (Nat.sub_le_sub_right (Nat.add_le_add_right ?_ _) _)) _) le
  dsimp only [ps]
  clear le all pos ps
  induction blocks with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (measure_valid h b ys p) ih

theorem verify_optimal (h : Live ds xs) (sorted : xs.Pairwise Before)
    (blocks : List (List Var)) (found : verify ds xs blocks = some a) :
    a.order.Perm xs ∧ a.cost = problem.cost ds a.order ∧
      (∀ ys, ys.Perm xs → a.cost ≤ problem.cost ds ys) ∧ a.work = 0 ∧ a.peak = 0 := by
  have base := baseline h sorted
  have le := lower h (List.Perm.refl xs) blocks
  simp only [verify] at found
  split at found
  · rename_i eq
    cases found
    exact ⟨.rfl,base.symm,fun _ q => eq ▸ lower h q blocks,rfl,rfl⟩
  split at found
  · rename_i win
    cases found
    obtain ⟨_,valid,cost⟩ := win
    rw [Sparse.capped_eq] at cost
    exact ⟨List.isPerm_iff.mp valid,by simp only; omega,fun _ q => lower h q blocks,rfl,rfl⟩
  · contradiction

theorem optimal (h : Live ds xs) (sorted : xs.Pairwise Before)
    (found : solve ds xs = some a) :
    a.order.Perm xs ∧ a.cost = problem.cost ds a.order ∧
      (∀ ys, ys.Perm xs → a.cost ≤ problem.cost ds ys) ∧ a.work = 0 ∧ a.peak = 0 :=
  verify_optimal h sorted _ found

/-- At most one boundary per input test, plus the unfinished block.
Flattening all blocks recovers the original sequence. -/
theorem collect_bounds (ds : List BDD) (rev xs : List Var) :
    (collectBlocks ds rev xs).length ≤ xs.length + 1 ∧
    (collectBlocks ds rev xs).flatten = rev.reverse ++ xs := by
  induction xs generalizing ds rev with
  | nil =>
    cases rev <;> simp [collectBlocks]
  | cons v vs ih =>
    simp only [collectBlocks]
    split
    · obtain ⟨le,eq⟩ := ih (advance ds v) []
      exact ⟨Nat.succ_le_succ le,by simp [eq]⟩
    · obtain ⟨le,eq⟩ := ih (advance ds v) (v :: rev)
      exact ⟨Nat.le_succ_of_le le,by simp [eq]⟩

/-- Every call to collectBlocks advances the original order by one
test, regardless of where it starts or ends a block. -/
theorem frontier (h : Live ds xs) (sorted : xs.Pairwise Before)
    (front rest : List Var) (split : front ++ rest = xs) :
    let es := Space.finish ds front
    es.length ≤ ds.length + count ds ∧
    count es ≤ (ds.length + count ds) * count ds ∧
    ∀ v, count (advance es v) ≤ 2 * (ds.length + count ds) * count ds := by
  have total := baseline h sorted
  rw [← split,Space.cost_append] at total
  simpa only [problem_step] using Space.prefix_space h.red front (by omega)

/-- Profile exactly the branches in select, adding one score when a
mask is neither empty nor the current winning mask. The initial
all-false score is counted separately. -/
def selectProfile (ds : List BDD) (xs block : List Var) :
    List (List Var) → Piece → Piece × Nat
  | [], a => (a,0)
  | m :: ms, a =>
    if m.isEmpty || m == a.ones then selectProfile ds xs block ms a
    else
      let b := score ds xs block m
      let t := selectProfile ds xs block ms (if b.bonus > a.bonus then b else a)
      (t.1,t.2 + 1)

private theorem profile (ds : List BDD) (xs block : List Var)
    (ms : List (List Var)) (a : Piece) :
    let t := selectProfile ds xs block ms a
    t.1 = select ds xs block ms a ∧ t.2 ≤ ms.length := by
  induction ms generalizing a with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons m ms ih =>
    simp only [selectProfile,select,List.length_cons]
    split
    · exact ⟨(ih _).1,Nat.le_succ_of_le (ih _).2⟩
    · exact ⟨(ih _).1,Nat.succ_le_succ (ih _).2⟩

def calls (ds : List BDD) (xs block : List Var) : Nat :=
  (selectProfile ds xs block (masks ds xs) (score ds xs block [])).2 + 1

theorem calls_bound (ds : List BDD) (xs block : List Var) :
    (selectProfile ds xs block (masks ds xs) (score ds xs block [])).1 = measure ds xs block ∧
    calls ds xs block ≤ 4 := by
  refine ⟨(profile ..).1,?_⟩
  have tail (ms : List (List Var)) (short : ms.length ≤ 3) :
      (selectProfile ds xs block ([] :: ms) (score ds xs block [])).2 + 1 ≤ 4 := by
    rw [selectProfile,if_pos (by rfl)]
    exact Nat.succ_le_succ (Nat.le_trans (profile ..).2 short)
  unfold calls masks
  split <;> exact tail _ (by simp)

/-- The projection itself is polynomial even when the balanced
search is skipped. The guard bounds all calls and trials in a search
that runs. Its frames hold root references to this projection only. -/
theorem score_resources (h : Live ds xs) (block ones : List Var) :
    let es := signed ds xs block ones
    let zs := support es
    let n := xs.length
    let r := ds.length
    es.length ≤ r ∧ count es ≤ r * count ds ∧ zs.length ≤ n ∧
    (4^zs.length ≤ (n+1)^2 → (Space.solve es zs).work ≤ (n+1)^2) ∧
    (Space.solve es zs).peak ≤ (n+2) * (3 * (r + r * count ds)) := by
  intro es zs n r
  have len : zs.length ≤ n :=
    Nat.le_trans (Nat.le_of_eq (signed_perm h (.refl xs) block ones).length_eq.symm)
      (List.length_filter_le ..)
  have rows := signed_length ds xs block ones
  have nodes := signed_size h block ones
  exact ⟨rows,nodes,len,fun cap => Nat.le_trans (Space.solve_four es zs) cap,
    Nat.le_trans (Space.solve_peak es zs) (Nat.mul_le_mul (Nat.add_le_add_right len _)
      (Nat.mul_le_mul_left _ (Nat.add_le_add rows nodes)))⟩

private theorem width_bound (gs : List (List Var × List Var)) (xs : List Var) :
    width gs xs ≤ max gs.length 1 := by
  induction xs with
  | nil => exact Nat.le_max_right ..
  | cons v vs ih =>
    rw [width,List.countP_eq_length_filter]
    exact Nat.max_le.mpr ⟨Nat.le_trans (List.length_filter_le ..) (Nat.le_max_left ..),ih⟩

/-- Charge the full balanced-search allowance for every candidate
mask, including projections settled by symmetry or simple counting. -/
theorem resources (ds : List BDD) (xs : List Var) :
    let bs := segments ds xs
    let n := xs.length
    let attempts := (bs.map (calls ds xs)).sum
    bs.length ≤ n+1 ∧
    width ((bs.map (measure ds xs)).map Piece.key) xs ≤ n+1 ∧
    attempts ≤ 4*(n+1) ∧ attempts * (n+1)^2 ≤ 4*(n+1)*(n+1)^2 := by
  intro bs n attempts
  have len : bs.length ≤ n+1 := (collect_bounds ds [] xs).1
  have cap (blocks : List (List Var)) : (blocks.map (calls ds xs)).sum ≤ 4*blocks.length := by
    induction blocks with
    | nil => simp
    | cons b rest ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Nat.add_comm (_ * _)]
      exact Nat.add_le_add (calls_bound ds xs b).2 ih
  have limit : attempts ≤ 4*(n+1) := Nat.le_trans (cap bs) (Nat.mul_le_mul_left _ len)
  refine ⟨len,Nat.le_trans (width_bound ..) ?_,limit,Nat.mul_le_mul_right _ limit⟩
  rw [List.length_map,List.length_map]
  exact Nat.max_le.mpr ⟨len,Nat.succ_le_succ (Nat.zero_le _)⟩

#print axioms lower
#print axioms optimal
#print axioms frontier
#print axioms score_resources
#print axioms resources
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Blocks
