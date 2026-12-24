import HandlerSCTShannon
import HandlerSCTRestrictionSize

/-!
A swap may fix each root separately or permute distinct roots. In
either case rebuilding yields the same set of decisions. Check the
four cofactors of each root once, transposing the two mixed cofactors
when looking for its partner.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Exchange

def swap (v w z : Var) := if z = v then w else if z = w then v else z

/-- Compare up to k decisions without unfolding a shared DAG as an
unbounded tree. A stamp mismatch rejects immediately. Exhaustion
keeps both branches of the search. -/
private def compareNodes : Nat → BDD → BDD → Option Nat
  | k, .leaf a, .leaf b => if a == b then some k else none
  | k+1, .node v l r s, .node w x y t =>
    if s == t && v == w then
      match compareNodes k l x with
      | none => none
      | some left => compareNodes (min left k) r y
    else none
  | _, .leaf _, .node .. | _, .node .., .leaf _ | 0, .node .., .node .. => none
termination_by k _ _ => k
decreasing_by all_goals omega

private theorem compareNodes_eq {a b : BDD} {k : Nat}
    (hit : (compareNodes k a b).isSome) : a = b := by
  induction k using Nat.strongRecOn generalizing a b with
  | ind k ih =>
    cases a <;> cases b <;> cases k <;> rw [compareNodes] at hit <;> try contradiction
    all_goals try
      split at hit
      · exact congrArg BDD.leaf (beq_iff_eq.mp (by assumption))
      · contradiction
    rename_i v l r s w x y t k
    split at hit
    · rename_i checks
      obtain ⟨stamp,test⟩ := Bool.and_eq_true_iff.mp checks
      obtain rfl := beq_iff_eq.mp stamp
      obtain rfl := beq_iff_eq.mp test
      split at hit
      · contradiction
      · rename_i left found
        have low := ih k (Nat.lt_succ_self k) (a := l) (b := x) (by simp [found])
        have high := ih _ (Nat.lt_succ_of_le (Nat.min_le_right left k)) hit
        rw [low,high]
    · contradiction

private abbrev Row := (BDD × BDD) × (BDD × BDD)

private def row (v w : Var) (d : BDD) : Row :=
  let a := cofactors v d
  (cofactors w a.1, cofactors w a.2)

private def exchanged (k : Nat) (a b : Row) : Bool :=
  (compareNodes k a.1.2 b.2.1).isSome && (compareNodes k a.2.1 b.1.2).isSome &&
  (compareNodes k a.1.1 b.1.1).isSome && (compareNodes k a.2.2 b.2.2).isSome

def check (ds : List BDD) (v w : Var) :=
  v == w ||
    let m := count ds
    let k := m * m
    let rs := ds.map (row v w)
    rs.all fun a => (compareNodes k a.1.2 a.2.1).isSome || rs.any (exchanged k a)

theorem swap_left (v w : Var) : swap v w v = w := by simp [swap]

theorem swap_right (v w : Var) : swap v w w = v := by
  by_cases eq : w = v <;> simp [swap,eq]

theorem swap_other {v w z : Var} (hv : z ≠ v) (hw : z ≠ w) : swap v w z = z := by
  simp [swap,hv,hw]

theorem involution (v w z : Var) : swap v w (swap v w z) = z := by
  by_cases hv : z = v
  · rw [hv,swap_left,swap_right]
  by_cases hw : z = w
  · rw [hw,swap_right,swap_left]
  rw [swap_other hv hw,swap_other hv hw]

variable {ds : List BDD} {d : BDD} {xs ys : List Var} {v w z : Var}

private theorem perm_iff (nd : xs.Nodup) (both : v ∈ xs ↔ w ∈ xs) :
    (xs.map (swap v w)).Perm xs := by
  have incl : ∀ x ∈ xs, swap v w x ∈ xs := by
    intro x hx
    by_cases hv : x = v
    · subst x
      rw [swap_left]
      exact both.mp hx
    by_cases hw : x = w
    · subst x
      rw [swap_right]
      exact both.mpr hx
    exact (swap_other hv hw).symm ▸ hx
  have nd' : (xs.map (swap v w)).Nodup :=
    List.pairwise_map.mpr (nd.imp fun ne eq =>
      ne (by simpa only [involution] using congrArg (swap v w) eq))
  apply List.perm_iff_count.mpr
  intro x
  have mem : x ∈ xs.map (swap v w) ↔ x ∈ xs := by
    constructor
    · intro hx
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
      exact incl y hy
    · exact fun hx => List.mem_map.mpr ⟨_,incl x hx,involution ..⟩
  rw [nd.count,nd'.count]
  simp only [mem]

theorem perm (v w : Var) (xs : List Var) (nd : xs.Nodup) (hv : v ∈ xs) (hw : w ∈ xs) :
    (xs.map (swap v w)).Perm xs := perm_iff nd ⟨fun _ => hw,fun _ => hv⟩

private theorem index (v w z : Var) (xs : List Var) :
    (xs.map (swap v w)).idxOf z = xs.idxOf (swap v w z) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have eq : (swap v w x == z) = (x == swap v w z) := by
      apply Bool.eq_iff_iff.mpr
      simp only [beq_iff_eq]
      constructor
      · intro h
        rw [← h,involution]
      · intro h
        rw [h,involution]
    simp only [List.map_cons,List.idxOf_cons,eq,ih]

private theorem mate (hd : d ∈ ds) (ok : check ds v w = true) (ne : v ≠ w) :
    ∃ e ∈ ds, ∀ a b, cofactor w a (cofactor v b d) = cofactor w b (cofactor v a e) := by
  have all := (Bool.or_eq_true_iff.mp ok).resolve_left (fun h => ne (beq_iff_eq.mp h))
  have found := List.all_eq_true.mp all _ (List.mem_map_of_mem (f := row v w) hd)
  rcases Bool.or_eq_true_iff.mp found with fixed | moved
  · have mix : cofactor w true (cofactor v false d) = cofactor w false (cofactor v true d) :=
      compareNodes_eq fixed
    refine ⟨d,hd,?_⟩
    intro a b
    cases a <;> cases b <;> first | rfl | exact mix | exact mix.symm
  · obtain ⟨b,hb,tests⟩ := List.any_eq_true.mp moved
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hb
    simp only [exchanged,Bool.and_eq_true_iff] at tests
    obtain ⟨⟨⟨off,on⟩,lo⟩,hi⟩ := tests
    refine ⟨e,he,?_⟩
    intro a b
    cases a <;> cases b
    · exact compareNodes_eq lo
    · exact compareNodes_eq on
    · exact compareNodes_eq off
    · exact compareNodes_eq hi

theorem invariant (h : Live ds xs) (hd : d ∈ ds) (ok : check ds v w = true) :
    ∃ e ∈ ds, ∀ f : Var → Bool, eval d (fun x => f (swap v w x)) = eval e f := by
  by_cases eq : v = w
  · subst w
    refine ⟨d,hd,?_⟩
    intro f
    have id : (fun x => f (swap v v x)) = f := by
      funext x
      by_cases hv : x = v <;> simp [swap,hv]
    rw [id]
  obtain ⟨e,he,tests⟩ := mate hd ok eq
  refine ⟨e,he,?_⟩
  intro f
  have same := tests (f v) (f w)
  have a : assign (assign f w (f v)) v (f w) = fun x => f (swap v w x) := by
    funext x
    by_cases hv : x = v
    · simp [assign,swap,hv]
    by_cases hw : x = w <;> simp [assign,swap,hv,hw,Ne.symm eq]
  have b : assign (assign f w (f w)) v (f v) = f := by
    funext x
    by_cases hv : x = v
    · simp [assign,hv]
    by_cases hw : x = w <;> simp [assign,hv,hw,Ne.symm eq]
  have result := congrArg (fun k => eval k f) same
  rwa [cofactor_eval _ _ (cofactor_reduced _ _ (h.red d hd)),
    cofactor_eval _ _ (cofactor_reduced _ _ (h.red e he)),
    cofactor_eval _ _ (h.red d hd),cofactor_eval _ _ (h.red e he),a,b] at result

private theorem reverse {e : BDD} (eq : ∀ f : Var → Bool,
    eval d (fun x => f (swap v w x)) = eval e f) (f : Var → Bool) :
    eval e (fun x => f (swap v w x)) = eval d f := by
  simpa only [involution] using (eq (fun x => f (swap v w x))).symm

private theorem transport {e : BDD} (eq : ∀ f : Var → Bool,
    eval d (fun x => f (swap v w x)) = eval e f)
    (dep : Depends d z) : Depends e (swap v w z) := by
  obtain ⟨f,ne⟩ := dep
  refine ⟨fun x => f (swap v w x),?_⟩
  have step (b : Bool) : assign (fun x => f (swap v w x)) (swap v w z) b =
      fun x => assign f z b (swap v w x) := by
    funext x
    have eq : x = swap v w z ↔ swap v w x = z :=
      ⟨fun h => by rw [h,involution],fun h => by rw [← h,involution]⟩
    simp only [assign,eq]
  rw [step,step,reverse eq,reverse eq]
  exact ne

theorem perm_live (h : Live ds xs) (ok : check ds v w = true) :
    (xs.map (swap v w)).Perm xs := by
  have closed (x) (hx : x ∈ xs) : swap v w x ∈ xs := by
    obtain ⟨d,hd,dep⟩ := (h.support x).mp hx
    obtain ⟨e,he,eq⟩ := invariant h hd ok
    exact (h.support _).mpr ⟨e,he,transport eq dep⟩
  exact perm_iff h.once ⟨fun hv => by simpa only [swap_left] using closed v hv,
    fun hw => by simpa only [swap_right] using closed w hw⟩

theorem cost (h : Live ds xs) {v w : Var} (ok : check ds v w = true) (p : ys.Perm xs) :
    problem.cost ds (ys.map (swap v w)) = problem.cost ds ys := by
  have live := h.perm p
  have changed := live.perm (perm_live live ok)
  rw [cost_eq changed 0,cost_eq live 0]
  have pair {d e : BDD} (hd : d ∈ ds) (he : e ∈ ds)
      (eq : ∀ f : Var → Bool, eval d (fun x => f (swap v w x)) = eval e f) :
      build 0 (ys.map (swap v w)) d = build 0 ys e := by
    apply canonical (build_reduced ..) (build_reduced ..)
    intro f
    rw [eval_build _ changed.once (changed.framed hd),eval_build _ live.once (live.framed he)]
    simp only [rank,index]
    exact eq (fun x => f (rank 0 ys x))
  apply count_congr
  intro x
  constructor
  · intro mem
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
    obtain ⟨e,he,eq⟩ := invariant h hd ok
    exact List.mem_map.mpr ⟨e,he,(pair hd he eq).symm⟩
  · intro mem
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
    obtain ⟨e,he,eq⟩ := invariant h hd ok
    exact List.mem_map.mpr ⟨e,he,pair he hd (reverse eq)⟩

#print axioms cost
#print axioms perm
#print axioms perm_live
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Exchange
