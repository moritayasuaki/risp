import HandlerSCTClash
import HandlerSCTIncidence

/-!
Bound sharing at two successive levels below the roots. A child can
save a decision only when two roots choose it. Group such events by
overlapping support. Opposed first-test constraints can rule out two
savings in the same group, even if the groups overlap one another.

On a cycle of three-test disjunctions there are n groups, each saving
appears in three, and a grandchild serves at most three roots. This
gives n + (n - floor(n/3)) + ceil(n/3) without enumerating orders.
The checker verifies every incidence and conflict on the input.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Sharing

open Clash Matching

def next (xs : List Var) (d : BDD) := (choices xs d).flatMap (choices xs)

def pool (rs : List BDD) (options : BDD → List BDD) := (rs.flatMap options).eraseDups

def sources (xs : List Var) (rs : List BDD) (d : BDD) :=
  rs.filter fun r => (next xs r).contains d

def events (xs : List Var) (rs ps : List BDD) :=
  ps.filter fun c => decide (2 ≤ (owners xs rs c).length)

/-- Group potential savings that share an active variable. Only the
checked conflicts are used in the proof. -/
def groups (xs : List Var) (es : List BDD) :=
  es.map fun c => es.filter fun d => xs.any fun v => active v c && active v d

def covers (es : List BDD) (gs : List (List BDD)) :=
  es.all fun c => decide (3 ≤ gs.countP (fun g => g.contains c))

def exclusive (xs : List Var) (rs : List BDD) (gs : List (List BDD)) :=
  gs.all fun g =>
    g.length ≤ 3 && g.all fun c =>
      let a := arcs xs rs c
      g.all fun d => c == d || opposed a (arcs xs rs d)

def childrenOK (xs : List Var) (rs ps : List BDD) :=
  ps.all fun c => (label c).isSome && !rs.contains c && (owners xs rs c).length ≤ 2

def grandchildrenOK (xs : List Var) (rs ps qs : List BDD) :=
  qs.all fun c => (label c).isSome && !rs.contains c && !ps.contains c &&
    (sources xs rs c).length ≤ 3

def validate (xs : List Var) (rs ps qs : List BDD) (es : List BDD) :=
  childrenOK xs rs ps && grandchildrenOK xs rs ps qs &&
    (let gs := groups xs es
     covers es gs && exclusive xs rs gs)

def price (r m : Nat) := r + (r - m/3) + ((r+2)/3)

/-- Try a stable three-way partition. This only proposes an upper
bound. The incidence checks and the full price must agree. -/
def trial (xs : List Var) :=
  let first := xs.filter fun v => xs.idxOf v % 3 != 0
  let last := xs.filter fun v => xs.idxOf v % 3 == 1
  candidate (candidate xs first) last

def suggest (xs : List Var) (m c : Nat) := if m == c then xs else trial xs

def solve (ds : List BDD) (xs : List Var) : Option Space.Result :=
  let rs := decisions ds
  if rs.length < 3 || !(rs.all fun d => (choices xs d).length == 3) then none else
  let ps := pool rs (choices xs)
  let es := events xs rs ps
  let c := price rs.length es.length
  let m := count ds
  let ys := suggest xs m c
  if c ≤ m && Sparse.capped ds ys m == c &&
      validate xs rs ps (pool rs (next xs)) es then some ⟨ys,c,0,0⟩ else none

variable {ds : List BDD} {xs ys : List Var}

private theorem packed (h : Live ds ys) (p : ys.Perm xs)
    (rs ps : List BDD) (paid : rs ⊆ Matching.paid ds ys)
    (nd : ps.Nodup) (small : ∀ c ∈ ps, (owners xs rs c).length ≤ 2)
    (enough : covers (events xs rs ps) (groups xs (events xs rs ps)))
    (clash : exclusive xs rs (groups xs (events xs rs ps))) :
    3 * (ps.filter fun c => decide (2 ≤ (rs.map (Witness.pick ys)).count c)).length ≤
      (events xs rs ps).length := by
  let saved := ps.filter fun c => decide (2 ≤ (rs.map (Witness.pick ys)).count c)
  let es := events xs rs ps
  have cap (c) (hc : c ∈ saved) : 2 ≤ (rs.map (Witness.pick ys)).count c :=
    of_decide_eq_true (List.mem_filter.mp hc).2
  have index (c) (hc : c ∈ saved) : c ∈ es :=
    List.mem_filter.mpr ⟨(List.mem_filter.mp hc).1,decide_eq_true (Nat.le_trans (cap c hc)
      (Clash.count_le h p paid c))⟩
  have strict (c) (hc : c ∈ saved) :=
    forced h p paid (small c (List.mem_filter.mp hc).1) (cap c hc)
  have len : (groups xs es).length = es.length := List.length_map _
  refine Nat.le_trans (Incidence.pack saved (groups xs es) (nd.filter _) ?_ ?_) (Nat.le_of_eq len)
  · exact fun c hc => of_decide_eq_true (List.all_eq_true.mp enough c (index c hc))
  · intro g hg c hc cg d hd dg
    have row := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp clash g hg)).2
    have check := List.all_eq_true.mp (List.all_eq_true.mp row c cg) d dg
    rcases Bool.or_eq_true_iff.mp check with same | inv
    · exact beq_iff_eq.mp same
    · exact (conflict inv (strict c hc) (strict d hd)).elim

theorem lower (h : Live ds xs) (p : ys.Perm xs) :
    let rs := decisions ds
    let ps := pool rs (choices xs)
    let qs := pool rs (next xs)
    let es := events xs rs ps
    validate xs rs ps qs es → price rs.length es.length ≤ problem.cost ds ys := by
  intro rs ps qs es valid
  have live := h.perm p
  have roots : rs ⊆ Matching.paid ds ys := by
    intro d hd
    obtain ⟨mem,node⟩ := List.mem_filter.mp hd
    exact (paid_root live mem node).1
  obtain ⟨both,groupsOK⟩ := Bool.and_eq_true_iff.mp valid
  obtain ⟨ch,gr⟩ := Bool.and_eq_true_iff.mp both
  have one (c) (hc : c ∈ ps) :
      (label c).isSome ∧ c ∉ rs ∧ (owners xs rs c).length ≤ 2 := by
    simpa [and_assoc] using List.all_eq_true.mp ch c hc
  have two (c) (hc : c ∈ qs) :
      (label c).isSome ∧ c ∉ rs ∧ c ∉ ps ∧ (sources xs rs c).length ≤ 3 := by
    simpa [and_assoc] using List.all_eq_true.mp gr c hc
  let f := Witness.pick ys
  let g := fun d => f (f d)
  have first (d) (hd : d ∈ rs) : f d ∈ choices xs d := Clash.mem live p (roots hd)
  have inside (d) (hd : d ∈ rs) : f d ∈ ps :=
    List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨d,hd,first d hd⟩)
  have paid (d) (hd : d ∈ rs) : f d ∈ Matching.paid ds ys :=
    Witness.paid live (roots hd) (one _ (inside d hd)).1
  have second (d) (hd : d ∈ rs) : g d ∈ next xs d :=
    List.mem_flatMap.mpr ⟨_,first d hd,Clash.mem live p (paid d hd)⟩
  have inside' (d) (hd : d ∈ rs) : g d ∈ qs :=
    List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨d,hd,second d hd⟩)
  rw [← paid_length]
  obtain ⟨enough,clash⟩ := Bool.and_eq_true_iff.mp groupsOK
  refine Incidence.total rs ps qs _ f g (h.nd.filter _) (unique_list _) (unique_list _)
    (fun c hc => (one c hc).2.1) (fun c hc => (two c hc).2.1)
    (fun c hc => (two c hc).2.2.1) roots ?_ ?_ ?_ ?_ ?_ ?_ es.length
    (packed live p rs ps roots (unique_list _) (fun c hc => (one c hc).2.2) enough clash)
  · intro c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    exact paid d hd
  · intro c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    exact Witness.paid live (paid d hd) (two _ (inside' d hd)).1
  · intro c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    exact inside d hd
  · intro c hc
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hc
    exact inside' d hd
  · exact fun c hc => Nat.le_trans (Incidence.count_le rs f _ c first) (one c hc).2.2
  · exact fun c hc => Nat.le_trans (Incidence.count_le rs g _ c second) (two c hc).2.2.2

theorem optimal (h : Live ds xs) (sorted : xs.Pairwise Before) {a : Space.Result}
    (found : solve ds xs = some a) :
    a.order.Perm xs ∧ a.cost = problem.cost ds a.order ∧
      (∀ ys, ys.Perm xs → a.cost ≤ problem.cost ds ys) ∧ a.work = 0 ∧ a.peak = 0 := by
  have base := baseline h sorted
  simp only [solve] at found
  split at found
  · contradiction
  split at found
  · rename_i ok
    cases found
    obtain ⟨cost,valid⟩ := Bool.and_eq_true_iff.mp ok
    have perm (m c) : (suggest xs m c).Perm xs := by
      unfold suggest
      split
      · exact .refl xs
      · exact (candidate_perm ..).trans (candidate_perm ..)
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,Sparse.capped_eq] at cost
    refine ⟨perm ..,?_,fun _ q => lower h q valid,rfl,rfl⟩
    unfold suggest at cost ⊢
    split
    · rename_i eq
      exact (beq_iff_eq.mp eq).symm.trans base.symm
    · rename_i ne
      rw [if_neg ne] at cost
      simp only [beq_iff_eq] at ne
      simp only
      omega
  · contradiction

private theorem flat (rs : List BDD) (f : BDD → List BDD) (k : Nat)
    (bound : ∀ d, (f d).length ≤ k) :
    (rs.flatMap f).length ≤ rs.length * k := by
  induction rs with
  | nil => simp
  | cons d ds ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm (_ * _)]
    exact Nat.add_le_add (bound d) ih

private theorem short (rs : List BDD) (f : BDD → List BDD) :
    (pool rs f).length ≤ (rs.flatMap f).length :=
  size_le (unique_list _) (fun _ m => List.mem_eraseDups.mp m)

/-- Size the pools and the entire family of groups before testing
any incidence conditions. The bounds apply even on failure. -/
theorem resources (xs : List Var) (rs : List BDD) :
    let ps := pool rs (choices xs)
    let qs := pool rs (next xs)
    let es := events xs rs ps
    let gs := groups xs es
    ps.length ≤ rs.length * xs.length ∧
    qs.length ≤ rs.length * (xs.length * xs.length) ∧
    es.length ≤ ps.length ∧ gs.length = es.length ∧
    (∀ g ∈ gs, g.length ≤ es.length) ∧
    ∀ c, (arcs xs rs c).length ≤ rs.length * xs.length := by
  intro ps qs es gs
  have choices' := choices_length xs
  refine ⟨Nat.le_trans (short ..) (flat rs _ _ choices'),
    Nat.le_trans (short ..) (flat rs _ _ ?_),List.length_filter_le ..,
    List.length_map _,?_,arcs_length xs rs⟩
  · intro d
    exact Nat.le_trans (flat (choices xs d) _ _ choices')
      (Nat.mul_le_mul_right _ (choices' d))
  · intro g hg
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp hg
    exact List.length_filter_le ..

#print axioms resources
#print axioms packed
#print axioms lower
#print axioms optimal
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Sharing
