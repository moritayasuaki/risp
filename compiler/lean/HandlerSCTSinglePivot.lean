import HandlerSCTSingleTime

/-!
Compile CNF failure counts to sums of prices for pairs of roots.
The distinguished test is none. A source variable is true when its
test precedes none. A pair on a support T consists of its conjunction
and the chosen single test. The only discount is for choosing the last
test. A positive last-test indicator can therefore use one pair for
each *other* choice, with an order-independent integer correction.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.SinglePivot
open SingleSAT

abbrev Test := Option Nat

structure Order where
  rank : Test → Nat
  unique : ∀ x y, rank x = rank y → x = y

def assignment (o : Order) (i : Nat) : Bool := decide (o.rank (some i) < o.rank none)

structure Gadget where
  last : Test
  support : List Test

def Valid (k : Nat) (g : Gadget) : Prop :=
  g.last ∈ g.support ∧ g.support.Nodup ∧ 2 ≤ g.support.length ∧ g.support.length ≤ k+1

def lastIn (o : Order) (ds : List Test) (x : Test) : Bool :=
  ds.all fun y => decide (o.rank y ≤ o.rank x)

def Price (o : Order) (g : Gadget) : Int :=
  (g.support.length : Int) + 1 - if lastIn o g.support g.last then 1 else 0

structure Block where
  pairs : List Gadget
  offset : Int

def value (o : Order) (b : Block) : Int := (b.pairs.map (Price o)).sum + b.offset

def join (a b : Block) : Block := ⟨a.pairs ++ b.pairs,a.offset+b.offset⟩

theorem join_value (o : Order) (a b : Block) :
    value o (join a b) = value o a + value o b := by
  simp only [value,join,List.map_append,List.sum_append]
  omega

private theorem largest (o : Order) (x : Test) (ds : List Test) :
    ∃ w ∈ x::ds, ∀ y ∈ x::ds, o.rank y ≤ o.rank w := by
  induction ds generalizing x with
  | nil => exact ⟨x,List.mem_cons_self,by simp⟩
  | cons y ys ih =>
    obtain ⟨w,mem,le⟩ := ih y
    by_cases h : o.rank x ≤ o.rank w
    · refine ⟨w,List.mem_cons_of_mem _ mem,?_⟩
      intro v m
      rcases List.mem_cons.mp m with rfl|m
      · exact h
      · exact le v m
    · refine ⟨x,List.mem_cons_self,?_⟩
      intro v m
      rcases List.mem_cons.mp m with rfl|m
      · exact Nat.le_refl _
      · exact Nat.le_trans (le v m) (Nat.le_of_not_ge h)

private theorem count_unique (p : Test → Bool) (w : Test) (ds : List Test)
    (nd : ds.Nodup) (mem : w ∈ ds) (test : ∀ y ∈ ds, p y = true ↔ y = w) :
    ds.countP p = 1 := by
  induction ds with
  | nil => contradiction
  | cons y ys ih =>
    obtain ⟨away,rest⟩ := List.nodup_cons.mp nd
    have tail (z) (m : z ∈ ys) := test z (List.mem_cons_of_mem _ m)
    rw [List.countP_cons]
    rcases List.mem_cons.mp mem with eq|m
    · have off := List.countP_eq_zero.mpr (show ∀ z ∈ ys, ¬ p z = true from
        fun z hz yes => away (((tail z hz).mp yes).trans eq ▸ hz))
      rw [off,if_pos ((test y List.mem_cons_self).mpr eq.symm)]
    · have no : p y ≠ true := fun h => away ((test y List.mem_cons_self).mp h ▸ m)
      rw [ih rest m tail,if_neg no]

theorem one_last (o : Order) (x : Test) (ds : List Test) (nd : (x::ds).Nodup) :
    (x::ds).countP (lastIn o (x::ds)) = 1 := by
  obtain ⟨w,mem,le⟩ := largest o x ds
  apply count_unique _ w _ nd mem
  intro y m
  simp only [lastIn,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h => o.unique y w (Nat.le_antisymm (le y m) (h w mem)),fun eq => eq.symm ▸ le⟩

private theorem prices (o : Order) (ds ys : List Test) :
    ((ys.map fun y => Gadget.mk y ds).map (Price o)).sum =
      (ys.length : Int) * ((ds.length : Int) + 1) - ys.countP (lastIn o ds) := by
  induction ys with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,ih,List.length_cons,List.countP_cons]
    simp only [Price,Int.natCast_add,Int.natCast_one,Int.add_mul,Int.one_mul]
    split <;> omega

/-- Avoid repeated variables, also when one variable has both signs. -/
private def vars : List Nat → List Test
  | [] => []
  | i::is =>
    let tail := vars is
    if some i ∈ tail then tail else some i :: tail

private theorem vars_spec (s : List Nat) :
    (none::vars s).Nodup ∧ (vars s).length ≤ s.length ∧
      ∀ i, some i ∈ vars s ↔ i ∈ s := by
  induction s with
  | nil => simp [vars]
  | cons x xs ih =>
    obtain ⟨nd,len,mem⟩ := ih
    rw [vars]
    split
    · rename_i seen
      refine ⟨nd,by simp; omega,?_⟩
      intro i
      rw [mem,List.mem_cons]
      exact ⟨Or.inr,fun h => h.elim (fun e => e.symm ▸ (mem x).mp seen) id⟩
    · rename_i no
      obtain ⟨absent,rest⟩ := List.nodup_cons.mp nd
      exact ⟨by simp [absent,no,rest],by simpa using len,by simp [mem]⟩

private theorem monomial (o : Order) (s : List Nat) :
    lastIn o (none::vars s) none = s.all (assignment o) := by
  apply Bool.eq_iff_iff.mpr
  simp only [lastIn,List.all_eq_true,assignment,decide_eq_true_eq]
  have mem := (vars_spec s).2.2
  constructor
  · intro le i hi
    have lt := le (some i) (List.mem_cons_of_mem _ ((mem i).mpr hi))
    exact Nat.lt_of_le_of_ne lt (fun e => (show (some i : Test) ≠ none by simp) (o.unique _ _ e))
  · intro lt t ht
    cases t with
    | none => exact Nat.le_refl _
    | some i =>
      have m := (List.mem_cons.mp ht).resolve_left (by simp)
      exact Nat.le_of_lt (lt i ((mem i).mp m))

/-- A constant monomial produces no pair. Otherwise the negative case
uses just the pivot and the positive case uses all other choices. -/
def term (s : List Nat) (pos : Bool) : Block :=
  if s = [] then ⟨[],if pos then 1 else -1⟩ else
  let ys := vars s
  let ds := none::ys
  let unit := (ds.length : Int) + 1
  if pos then ⟨ys.map (fun y => ⟨y,ds⟩),1-(ys.length:Int)*unit⟩
  else ⟨[⟨none,ds⟩],-unit⟩

theorem term_value (o : Order) (s : List Nat) (pos : Bool) :
    value o (term s pos) =
      if s.all (assignment o) then (if pos then 1 else -1) else 0 := by
  by_cases h : s = []
  · subst s
    simp [value,term]
  have count := one_last o none (vars s) (vars_spec s).1
  rw [List.countP_cons,monomial] at count
  cases pos
  · simp only [term,if_neg h,Bool.false_eq_true,if_false,value,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,Price,monomial]
    split <;> omega
  · simp only [term,if_neg h,if_true,value,prices]
    cases e : s.all (assignment o) <;> simp only [e,Bool.false_eq_true,if_false,if_true] at * <;> omega

theorem term_bounds (s : List Nat) (pos : Bool) :
    (term s pos).pairs.length ≤ s.length ∧
      ∀ g ∈ (term s pos).pairs, Valid s.length g := by
  by_cases h : s = []
  · subst s
    simp [term]
  obtain ⟨nd,len,mem⟩ := vars_spec s
  have nz : 0 < (vars s).length := by
    match s with
    | [] => contradiction
    | i::is => exact List.length_pos_of_mem ((mem i).mpr List.mem_cons_self)
  have ok (y : Test) (m : y ∈ none::vars s) : Valid s.length ⟨y,none::vars s⟩ :=
    ⟨m,nd,by rw [List.length_cons]; omega,by rw [List.length_cons]; omega⟩
  cases pos
  · simp only [term,if_neg h,Bool.false_eq_true,if_false,List.length_cons,List.length_nil,
      List.mem_singleton]
    exact ⟨by omega,by rintro _ rfl; exact ok _ List.mem_cons_self⟩
  · simp only [term,if_neg h,if_true,List.length_map]
    refine ⟨len,?_⟩
    intro g m
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp m
    exact ok _ (List.mem_cons_of_mem _ hy)

/-- The failure of a positive literal contributes 1−x, so it produces
two terms. The failure of a negative literal contributes just x. -/
def expand (s : List Nat) (pos : Bool) : List Lit → Block
  | [] => term s pos
  | (i,true)::c => join (expand s pos c) (expand (i::s) (!pos) c)
  | (i,false)::c => expand (i::s) pos c

theorem expand_value (o : Order) (s : List Nat) (pos : Bool) (c : List Lit) :
    value o (expand s pos c) =
      if s.all (assignment o) && !(c.any (holds (assignment o))) then
        (if pos then 1 else -1) else 0 := by
  induction c generalizing s pos with
  | nil => simp [expand,term_value]
  | cons l c ih =>
    obtain ⟨i,b⟩ := l
    have eval : holds (assignment o) (i,b) = (assignment o i == b) := rfl
    cases b <;> simp only [expand,join_value,ih,List.any_cons,eval,List.all_cons]
      <;> cases pos <;> by_cases e : c.any (holds (assignment o)) = true
      <;> by_cases h : s.all (assignment o) = true
      <;> by_cases m : assignment o i = true
      <;> simp [e,h,m]

private theorem valid_le {a b : Nat} {g : Gadget} (h : a ≤ b) (hg : Valid a g) :
    Valid b g :=
  ⟨hg.1,hg.2.1,hg.2.2.1,Nat.le_trans hg.2.2.2 (Nat.succ_le_succ h)⟩

theorem expand_bounds (s : List Nat) (pos : Bool) (c : List Lit) :
    (expand s pos c).pairs.length ≤ 2^c.length * (s.length + c.length) ∧
      ∀ g ∈ (expand s pos c).pairs, Valid (s.length + c.length) g := by
  induction c generalizing s pos with
  | nil => simpa [expand] using term_bounds s pos
  | cons l c ih =>
    obtain ⟨i,b⟩ := l
    have left := ih s pos
    have right (v) := ih (i::s) v
    have arith : (i::s).length + c.length = s.length + (c.length+1) := by
      simp only [List.length_cons]
      omega
    have leftBound := Nat.le_trans left.1
      (Nat.mul_le_mul_left _ (show s.length + c.length ≤ s.length + (c.length+1) by omega))
    have rightBound (v) := (right v).1
    simp only [arith] at rightBound
    cases b
    · rw [expand,List.length_cons,Nat.pow_succ,Nat.mul_right_comm]
      refine ⟨by have := rightBound pos; omega,?_⟩
      rw [← arith]
      exact (right pos).2
    · rw [expand,List.length_cons,Nat.pow_succ,Nat.mul_right_comm]
      simp only [join,List.length_append]
      refine ⟨by have := rightBound (!pos); omega,?_⟩
      intro g mg
      rcases List.mem_append.mp mg with m|m
      · exact valid_le (by omega) (left.2 g m)
      · rw [← arith]
        exact (right (!pos)).2 g m

def compile : CNF → Block
  | [] => ⟨[],0⟩
  | c::cs => join (expand [] true c) (compile cs)

theorem compile_value (o : Order) (f : CNF) :
    value o (compile f) = (f.countP fun c => !(c.any (holds (assignment o)))) := by
  induction f with
  | nil => simp [compile,value]
  | cons c cs ih =>
    rw [compile,join_value,expand_value,ih,List.countP_cons]
    cases c.any (holds (assignment o)) <;> simp <;> omega

theorem compile_bounds {f : CNF} {k : Nat} (width : Width f k) :
    (compile f).pairs.length ≤ 2^k * k * f.length ∧
      ∀ g ∈ (compile f).pairs, Valid k g := by
  induction f with
  | nil => simp [compile]
  | cons c cs ih =>
    have w := width c List.mem_cons_self
    obtain ⟨prev,all⟩ := ih (fun d m => width d (List.mem_cons_of_mem _ m))
    have first := expand_bounds [] true c
    simp only [List.length_nil,Nat.zero_add] at first
    have size := Nat.le_trans first.1
      (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) w) w)
    simp only [compile,join,List.length_append,List.length_cons,Nat.mul_succ]
    refine ⟨by omega,?_⟩
    intro g m
    exact (List.mem_append.mp m).elim (fun h => valid_le w (first.2 g h)) (all g)

/-- Realize any finite assignment by putting true tests below the
pivot and false tests above it. The tail indices stay above the pivot. -/
def realize (n : Nat) (a : Nat → Bool) : Order where
  rank := fun
    | none => n
    | some i => if i < n ∧ a i then i else n+1+i
  unique := by
    intro x y h
    cases x <;> cases y <;> simp only [Option.some.injEq] at h ⊢
    · split at h <;> omega
    · split at h <;> omega
    · split at h <;> split at h <;> omega

theorem realized (a : Nat → Bool) {i n : Nat} (h : i < n) :
    assignment (realize n a) i = a i := by
  simp only [assignment,realize]
  by_cases e : a i = true <;> simp [e,h] <;> omega

private theorem finite_names (f : CNF) :
    ∃ n, ∀ c ∈ f, ∀ x ∈ c, x.1 < n := by
  suffices ∀ xs : List Lit, ∃ n, ∀ x ∈ xs, x.1 < n by
    obtain ⟨n,bound⟩ := this f.flatten
    exact ⟨n,fun c hc x hx => bound x (List.mem_flatten.mpr ⟨c,hc,hx⟩)⟩
  intro xs
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨n,h⟩ := ih
    refine ⟨n+x.1+1,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · omega
    · have := h y m
      omega

theorem compile_iff (f : CNF) :
    Sat f ↔ ∃ o : Order, ((compile f).pairs.map (Price o)).sum ≤ -(compile f).offset := by
  constructor
  · rintro ⟨a,ok⟩
    obtain ⟨n,bound⟩ := finite_names f
    refine ⟨realize n a,?_⟩
    have eq := compile_value (realize n a) f
    have zero : (f.countP fun c => !(c.any (holds (assignment (realize n a))))) = 0 := by
      apply List.countP_eq_zero.mpr
      intro c m
      obtain ⟨x,hx,sat⟩ := List.any_eq_true.mp (ok c m)
      have yes : c.any (holds (assignment (realize n a))) = true :=
        List.any_eq_true.mpr ⟨x,hx,by simpa only [holds,realized a (bound c m x hx)] using sat⟩
      simp [yes]
    rw [zero,value] at eq
    omega
  · rintro ⟨o,h⟩
    have eq := compile_value o f
    unfold value at eq
    have zero : (f.countP fun c => !(c.any (holds (assignment o)))) = 0 := by omega
    refine ⟨assignment o,?_⟩
    intro c m
    have no := (List.countP_eq_zero.mp zero) c m
    cases e : c.any (holds (assignment o)) with
    | false => exact (no (by rw [e]; rfl)).elim
    | true => rfl

private theorem literal_index {f : CNF} {c : List Lit} (m : c ∈ f)
    {x : Lit} (t : x ∈ c) : x.1 < SingleTime.arity f := by
  let step := fun (n : Nat) (v : Lit) => max n (v.1+1)
  have bound (xs : List Lit) (n : Nat) :
      n ≤ xs.foldl step n ∧ ∀ y ∈ xs, y.1 < xs.foldl step n := by
    induction xs generalizing n with
    | nil => simp
    | cons y ys ih =>
      obtain ⟨ge,rest⟩ := ih (step n y)
      rw [List.foldl_cons]
      refine ⟨Nat.le_trans (Nat.le_max_left _ _) ge,?_⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl|h
      · exact Nat.le_trans (Nat.le_max_right _ _) ge
      · exact rest z h
  exact (bound f.flatten 0).2 x (List.mem_flatten.mpr ⟨c,m,t⟩)

def testSet (f : CNF) : List Test := none :: (List.range (SingleTime.arity f)).map some

theorem universe_length (f : CNF) : (testSet f).length = SingleTime.arity f + 1 := by
  simp [testSet]

theorem universe_nodup (f : CNF) : (testSet f).Nodup := by
  refine List.nodup_cons.mpr ⟨by simp,?_⟩
  exact List.nodup_range.map some (fun _ _ ne e => ne (Option.some.inj e))

private theorem expand_support (f : CNF) {s : List Nat} {pos : Bool} {c : List Lit}
    (hs : ∀ i ∈ s, i < SingleTime.arity f) (hc : ∀ x ∈ c, x.1 < SingleTime.arity f)
    (g : Gadget) (m : g ∈ (expand s pos c).pairs) : g.support ⊆ testSet f := by
  induction c generalizing s pos with
  | nil =>
    have sub : (none::vars s) ⊆ testSet f := by
      intro y hy
      cases y with
      | none => exact List.mem_cons_self
      | some i =>
        have h := (vars_spec s).2.2 i |>.mp ((List.mem_cons.mp hy).resolve_left (by simp))
        exact List.mem_cons_of_mem _
          (List.mem_map_of_mem (List.mem_range.mpr (hs i h)))
    by_cases h : s = []
    · simp [expand,term,h] at m
    cases pos
    · simp only [expand,term,if_neg h,Bool.false_eq_true,if_false,List.mem_singleton] at m
      exact m.symm ▸ sub
    · simp only [expand,term,if_neg h,if_true] at m
      obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
      exact sub
  | cons l c ih =>
    obtain ⟨i,b⟩ := l
    have hd : ∀ j ∈ i::s, j < SingleTime.arity f := by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|h
      · exact hc _ List.mem_cons_self
      · exact hs j h
    have tl (x) (hx : x ∈ c) := hc x (List.mem_cons_of_mem _ hx)
    cases b
    · exact ih hd tl m
    · rw [expand,join] at m
      exact (List.mem_append.mp m).elim (ih hs tl) (ih hd tl)

theorem compile_support {f : CNF} {g : Gadget} (m : g ∈ (compile f).pairs) :
    g.support ⊆ testSet f := by
  suffices ∀ cs : CNF, cs ⊆ f → g ∈ (compile cs).pairs → g.support ⊆ testSet f from
    this f (fun _ h => h) m
  intro cs
  induction cs with
  | nil => simp [compile]
  | cons c cs ih =>
    intro sub mem
    rw [compile,join] at mem
    rcases List.mem_append.mp mem with h|h
    · have w := sub List.mem_cons_self
      exact expand_support f (by simp) (fun _ hx => literal_index w hx) g h
    · exact ih (fun _ hx => sub (List.mem_cons_of_mem _ hx)) h

/-- A price bound also controls the signed constant. -/
theorem price_bound (o : Order) {k : Nat} {gs : List Gadget}
    (ok : ∀ g ∈ gs, Valid k g) :
    0 ≤ (gs.map (Price o)).sum ∧
      (gs.map (Price o)).sum ≤ ((k+2)*gs.length : Nat) := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    have size := (ok g List.mem_cons_self).2.2.2
    have rest := ih (fun _ h => ok _ (List.mem_cons_of_mem _ h))
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,Price]
    split <;> omega

theorem compile_offset {f : CNF} {k : Nat} (h : Width f k) :
    (compile f).offset.natAbs ≤ (k+1)^2 * 2^k * f.length := by
  let o := realize 0 (fun _ => false)
  have val := compile_value o f
  rw [value] at val
  obtain ⟨len,ok⟩ := compile_bounds h
  have price := price_bound o ok
  have failures : (f.countP fun c => !(c.any (holds (assignment o)))) ≤ f.length :=
    List.countP_le_length
  have small : f.length ≤ (k+1)^2 * 2^k * f.length :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by decide)))
  have large : (k+2) * (compile f).pairs.length ≤ (k+1)^2 * 2^k * f.length := by
    calc
      _ ≤ (k+2) * (2^k * k * f.length) := Nat.mul_le_mul_left _ len
      _ = (k+2) * k * 2^k * f.length := by ac_rfl
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by
        rw [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
        omega))
  omega

#print axioms universe_length
#print axioms universe_nodup
#print axioms compile_support
#print axioms compile_offset
#print axioms one_last
#print axioms compile_bounds
#print axioms compile_value
#print axioms compile_iff
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.SinglePivot
