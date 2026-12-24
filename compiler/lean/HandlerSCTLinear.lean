import HandlerSCTCorrelated
import HandlerSCTBDD
import HandlerSCTRoots

/-!
The correlated flag family needs at most six ordered decisions per pair.
Each pair permits copying the source twice or retaining both originals.
All successful decisions share the same suffix.
-/
namespace Risp.HandlerGroup.SizeChange.Correlated
open ROBDD

def slot (i : Nat) (copy : Bool) : Var :=
  (i,some (if copy then 1 else i,false))

private def first : Var := (0,some (0,true))
private def source : Var := (1,some (1,false))

/-- Variables a,b allow the left slot to copy or keep. Variables c,d
play the same roles on the right. The pair condition is ac ∨ bd. -/
private def block (a b c d : Var) (tail : BDD) : BDD :=
  let keep := mk d (.leaf false) tail
  let copy := mk c (.leaf false) tail
  let either := mk c keep tail
  let low := mk b (.leaf false) keep
  let high := mk b copy either
  mk a low high

private def suffix (j : Nat) : Nat → BDD
  | 0 => .leaf true
  | n+1 =>
    let i := 2*j+2
    block (slot i true) (slot i false) (slot (i+1) true) (slot (i+1) false)
      (suffix (j+1) n)

def diagram (n : Nat) : BDD :=
  mk first (.leaf false) (mk source (.leaf false) (suffix 0 n))

private def Fits (u : Var) (d : BDD) := Reduced d ∧ After u d

private theorem Fits.zero {u} : Fits u (.leaf false) := ⟨trivial,trivial⟩

private theorem Fits.earlier {u v d} (h : Fits v d) (uv : Before u v) : Fits u d := by
  refine ⟨h.1,?_⟩
  cases d with
  | leaf => trivial
  | node => exact uv.trans h.2

private theorem Fits.branch {u v l r} (uv : Before u v) (hl : Fits v l) (hr : Fits v r) :
    Fits u (mk v l r) :=
  ⟨mk_reduced hl.1 hr.1 hl.2 hr.2,after_mk uv hl.2 hr.2⟩

private theorem block_ok {v a b c d : Var} {t : BDD} (va : Before v a) (ab : Before a b)
    (bc : Before b c) (cd : Before c d) (ht : Fits d t) : Fits v (block a b c d t) := by
  have keep := Fits.branch cd .zero ht
  have copy := Fits.branch bc .zero (ht.earlier cd)
  have either := Fits.branch bc keep (ht.earlier cd)
  exact Fits.branch va (.branch ab .zero (keep.earlier bc)) (.branch ab copy either)

private theorem copy_first (i : Nat) (hi : 1 < i) : Before (slot i true) (slot i false) := by
  right
  refine ⟨rfl,?_⟩
  change 2*1+1 < 2*i+1
  omega

private theorem suffix_ok (j n : Nat) (u : Var) (hu : u.1 < 2*j+2) : Fits u (suffix j n) := by
  induction n generalizing j u with
  | zero => exact ⟨trivial,trivial⟩
  | succ n ih =>
    rw [suffix]
    exact block_ok (.inl hu) (copy_first _ (by omega)) (.inl (Nat.lt_succ_self _))
      (copy_first _ (by omega)) (ih (j+1) _ (by simp [slot]; omega))

theorem reduced (n : Nat) : Reduced (diagram n) := by
  have h := Fits.branch (show Before first source from .inl (by decide))
    .zero (suffix_ok 0 n source (by decide))
  exact mk_reduced trivial h.1 trivial h.2

private theorem block_eval (a b c d t f) :
    eval (block a b c d t) f = true ↔
      ((f a = true ∧ f c = true) ∨ (f b = true ∧ f d = true)) ∧ eval t f = true := by
  simp only [block,eval_mk,eval]
  grind

private def paired (f : Var → Bool) (j : Nat) (b : Bool) :=
  f (slot (2*j+2) b) = true ∧ f (slot (2*j+3) b) = true

private theorem suffix_eval (j n : Nat) (f : Var → Bool) :
    eval (suffix j n) f = true ↔ ∀ i < n, ∃ b, paired f (j+i) b := by
  induction n generalizing j with
  | zero => simp [suffix,eval]
  | succ n ih =>
    rw [suffix,Nat.forall_lt_succ_left]
    rw [block_eval,ih,Bool.exists_bool,or_comm (a := paired _ _ false)]
    simp only [paired,Nat.add_zero,Nat.add_right_comm j 1 _,Nat.add_assoc]

private theorem mask (n : Nat) (f : Var → Bool) (h : ∀ i < n, ∃ b, paired f i b) :
    ∃ x, x < 2^n ∧ ∀ i < n, paired f i (x.testBit i) := by
  induction n with
  | zero => exact ⟨0,by decide,by simp⟩
  | succ n ih =>
    rw [Nat.forall_lt_succ_right] at h
    obtain ⟨x,hx,ok⟩ := ih h.1
    obtain ⟨b,yes⟩ := h.2
    let y := if b then 2^n else 0
    have lt : 2^n < 2^(n+1) := Nat.pow_lt_pow_right (by decide) (by omega)
    refine ⟨x ||| y,Nat.or_lt_two_pow (Nat.lt_trans hx lt) ?_,?_⟩
    · unfold y; split <;> omega
    rw [Nat.forall_lt_succ_right]
    constructor
    · intro i hi
      cases b <;> simpa [y,show n ≠ i by omega] using ok i hi
    · cases b <;> simpa [y,Nat.testBit_lt_two_pow hx] using yes

theorem slot_at (n x i : Nat) (hi : i < 2*n) :
    (graph n x).arcs[i+2]? = some (slot (i+2) (x.testBit (i/2))).2 := by
  simp only [graph,List.getElem?_cons_succ,List.getElem?_map,List.getElem?_range hi]
  rfl

private theorem graph_eval (n x : Nat) (f : Var → Bool) :
    Accept (fun i a => f (i,a)) 0 (graph n x).arcs ↔
      f first = true ∧ f source = true ∧ ∀ i < n, paired f i (x.testBit i) := by
  rw [Accept.iff_lookup]
  constructor
  · intro ok
    refine ⟨ok 0 _ rfl,ok 1 _ rfl,fun i hi => ?_⟩
    have l := ok _ _ (slot_at n x (2*i) (by omega))
    have r := ok _ _ (slot_at n x (2*i+1) (by omega))
    rw [show 2*i/2 = i by omega] at l
    rw [show (2*i+1)/2 = i by omega] at r
    exact ⟨l,r⟩
  · rintro ⟨h,t,all⟩ (_ | _ | i) a hit
    · cases hit; exact h
    · cases hit; exact t
    have lt : i < 2*n := by
      have bound := (List.getElem?_eq_some_iff.mp hit).choose
      simp [graph] at bound
      omega
    rw [slot_at n x i lt] at hit
    cases hit
    have ⟨l,r⟩ := all (i/2) (by omega)
    rcases show i+2 = 2*(i/2)+2 ∨ i+2 = 2*(i/2)+3 by omega with eq | eq
    · rw [eq]; exact l
    · rw [eq]; exact r

theorem eval_iff (n : Nat) (f : Var → Bool) :
    eval (diagram n) f = true ↔ ∃ g ∈ saturate (base n), Accept (fun i a => f (i,a)) 0 g.arcs := by
  have test (a b : Bool) : (if a then b else false) = true ↔ a = true ∧ b = true := by
    cases a <;> simp
  simp only [diagram,eval_mk,eval,test,suffix_eval,Nat.zero_add]
  constructor
  · rintro ⟨h,t,all⟩
    obtain ⟨x,hx,ok⟩ := mask n f all
    exact ⟨graph n x,(exact_masks n _).mpr ⟨x,hx,rfl⟩,(graph_eval n x f).mpr ⟨h,t,ok⟩⟩
  · rintro ⟨g,hg,yes⟩
    obtain ⟨x,_,rfl⟩ := (exact_masks n _).mp hg
    obtain ⟨h,t,ok⟩ := (graph_eval n x f).mp yes
    exact ⟨h,t,fun i hi => ⟨_,ok i hi⟩⟩

/-- Reachable decision nodes, including the root. Both terminals are
excluded. Structural equality counts a shared suffix only once. -/
def Nodes : BDD → BDD → Prop
  | .leaf _, _ => False
  | .node v l r s, d => d = .node v l r s ∨ Nodes l d ∨ Nodes r d

private theorem branch_cases {v l r d} (h : Nodes (mk v l r) d) :
    d = mk v l r ∨ Nodes l d ∨ Nodes r d := by
  unfold mk at *
  split at h
  · exact .inr (.inl h)
  · rename_i ne
    rw [if_neg ne]
    exact h

private theorem block_pool (a b c d t) :
    ∃ ds : List BDD, ds.length = 6 ∧ ∀ z, Nodes (block a b c d t) z → z ∈ ds ∨ Nodes t z := by
  let keep := mk d (.leaf false) t
  let copy := mk c (.leaf false) t
  let either := mk c keep t
  let low := mk b (.leaf false) keep
  let high := mk b copy either
  refine ⟨[mk a low high,low,high,copy,either,keep],rfl,?_⟩
  intro z hz
  have k (h : Nodes keep z) : z = keep ∨ Nodes t z := by
    rcases branch_cases h with eq | bot | tail
    · exact .inl eq
    · contradiction
    · exact .inr tail
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rcases branch_cases hz with eq | l | r
  · exact .inl (.inl eq)
  · rcases branch_cases l with eq | bot | tail
    · exact .inl (.inr (.inl eq))
    · contradiction
    · exact (k tail).imp_left (fun e => by simp [e])
  · rcases branch_cases r with eq | cp | either'
    · exact .inl (.inr (.inr (.inl eq)))
    · rcases branch_cases cp with eq | bot | tail
      · exact .inl (.inr (.inr (.inr (.inl eq))))
      · contradiction
      · exact .inr tail
    · rcases branch_cases either' with eq | kept | tail
      · exact .inl (.inr (.inr (.inr (.inr (.inl eq)))))
      · exact (k kept).imp_left (fun e => by simp [e])
      · exact .inr tail

private theorem suffix_pool (j n : Nat) :
    ∃ ds : List BDD, ds.length = 6*n ∧ ∀ z, Nodes (suffix j n) z → z ∈ ds := by
  induction n generalizing j with
  | zero => exact ⟨[],rfl,fun _ h => False.elim h⟩
  | succ n ih =>
    obtain ⟨tail,size,sub⟩ := ih (j+1)
    let i := 2*j+2
    obtain ⟨top,six,mem⟩ := block_pool (slot i true) (slot i false)
      (slot (i+1) true) (slot (i+1) false) (suffix (j+1) n)
    refine ⟨top ++ tail,by rw [List.length_append,six,size]; omega,?_⟩
    exact fun z hz => List.mem_append.mpr ((mem z hz).imp_right (sub z))

theorem pool (n : Nat) :
    ∃ ds : List BDD, ds.length = 6*n+2 ∧ ∀ d, Nodes (diagram n) d → d ∈ ds := by
  obtain ⟨tail,size,mem⟩ := suffix_pool 0 n
  refine ⟨diagram n :: mk source (.leaf false) (suffix 0 n) :: tail,by simp [size],?_⟩
  intro z hz
  rcases branch_cases hz with eq | bot | more
  · exact List.mem_cons.mpr (.inl eq)
  · contradiction
  rw [List.mem_cons,List.mem_cons]
  right
  rcases branch_cases more with eq | bot | sub
  · exact .inl eq
  · contradiction
  · exact .inr (mem z sub)

/-- All distinct reachable decision nodes fit into a linear pool. -/
theorem linear (n : Nat) (ds : List BDD) (once : ds.Nodup)
    (reachable : ∀ d ∈ ds, Nodes (diagram n) d) : ds.length ≤ 6*n+2 := by
  obtain ⟨store,size,mem⟩ := pool n
  rw [← size]
  exact size_le once fun d hd => mem d (reachable d hd)

#print axioms reduced
#print axioms eval_iff
#print axioms pool
#print axioms linear

end Risp.HandlerGroup.SizeChange.Correlated
