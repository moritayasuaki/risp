import HandlerSCTSelectLoad
import HandlerSCTSelectTag
import HandlerSCTRestrictionSize

/-!
Store the selector and the original forest's tag bits before the large
data block. The constructor expands only this prefix. Each nonconstant
terminal is a restriction of one original diagram. Sharing those diagrams
keeps the number of distinct nodes polynomial for logarithmic prefixes.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Bank

variable {s : Bank} {z v : Var} {xs ys σ τ pre tags : List Var} {cs : List Env}
    {ds : List BDD} {d : BDD} {a b : Env}

theorem Loaded.label_at (h : s.Loaded ds xs z τ σ) (a : Env) :
    s.label a = lookupTag s.tags (cube s.tags) (payload ds z ++ payload ds z) a := by
  have nd : s.tags.Nodup :=
    (List.nodup_cons.mp (List.nodup_append.mp (List.nodup_append.mp h.good.nd).1).2.1).2
  have len : (payload ds z ++ payload ds z).length = 2*ds.length := by
    simp [payload,Nat.two_mul]
  have cap : (payload ds z ++ payload ds z).length ≤ (cube s.tags).length := by
    rw [len,cube_length,h.tags]
    exact (scale_bound ds).1
  have eq := lookupTag_layout (fun _ m => m) (cube_nd nd) cap
  rw [len,cube_length,h.tags,← h.labels] at eq
  obtain ⟨b,m,e⟩ := cube_all s.tags a
  exact (h.good.tag a b e).trans ((List.map_inj_left.mp eq.symm b m).trans
    (lookupTag_same e _ _).symm)

def pickRoot (tags : List Var) (a : Env) : List Env → List BDD → BDD
  | c::cs, d::ds => if matchesAt tags a c then d else pickRoot tags a cs ds
  | _, _ => .leaf false

private theorem pickRoot_mem (tags : List Var) (a : Env) (cs : List Env) (ds : List BDD) :
    pickRoot tags a cs ds = .leaf false ∨ pickRoot tags a cs ds ∈ ds := by
  induction cs generalizing ds with
  | nil => exact .inl rfl
  | cons c cs ih =>
    cases ds with
    | nil => exact .inl rfl
    | cons d ds =>
      rw [pickRoot]
      split
      · exact .inr List.mem_cons_self
      exact (ih ds).imp_right (List.mem_cons_of_mem _)

private theorem pickRoot_eval (tags : List Var) (a : Env) (cs : List Env) (ds : List BDD)
    (z : Var) : gate z (eval (pickRoot tags a cs ds)) = lookupTag tags cs (payload ds z) a := by
  induction cs generalizing ds with
  | nil => funext b; simp [pickRoot,gate,eval,lookupTag]
  | cons c cs ih =>
    cases ds with
    | nil => funext b; simp [pickRoot,gate,eval,lookupTag,payload]
    | cons d ds =>
      rw [pickRoot,show payload (d::ds) z = gate z (eval d)::payload ds z from rfl,lookupTag]
      split
      · rfl
      exact ih _

/-- Restrict the selected input root to the fixed prefix. -/
def fixBits (a : Env) : List Var → BDD → BDD
  | [], d => d
  | v::vs, d => fixBits a vs (cofactor v (a v) d)

theorem fixBits_spec (a : Env) (pre : List Var) (rd : Reduced d) :
    Reduced (fixBits a pre d) ∧ count [fixBits a pre d] ≤ count [d] ∧
    ∀ b, eval (fixBits a pre d) b = eval d (mix pre a b) := by
  induction pre generalizing d with
  | nil =>
    refine ⟨rd,Nat.le_refl _,fun b => ?_⟩
    have eq : mix [] a b = b := by funext i; simp [mix]
    rw [eq]; rfl
  | cons v vs ih =>
    obtain ⟨r,n,e⟩ := ih (cofactor_reduced v (a v) rd)
    refine ⟨r,Nat.le_trans n (Space.cofactor_size v (a v) rd),fun b => ?_⟩
    rw [fixBits,e,cofactor_eval _ _ rd]
    apply congrArg (eval d)
    funext i
    by_cases ne : i = v <;> simp [mix,assign,ne]

def branch (s : Bank) (ds : List BDD) (a : Env) :=
  pickRoot s.tags a (cube s.tags) (ds ++ ds)

theorem branch_small (s : Bank) (live : Live ds xs) (a : Env) :
    Reduced (branch s ds a) ∧ count [branch s ds a] ≤ count ds := by
  rcases pickRoot_mem s.tags a (cube s.tags) (ds ++ ds) with e|m
  · rw [branch,e]
    exact ⟨trivial,Nat.zero_le _⟩
  have mem : branch s ds a ∈ ds := (List.mem_append.mp m).elim id id
  exact ⟨live.red _ mem,Space.size_mono mem⟩

private theorem branch_eval (h : s.Loaded ds xs z τ σ) (a : Env) :
    s.label a = gate z (eval (branch s ds a)) := by
  rw [branch,pickRoot_eval,h.label_at]
  simp [payload]

def attach (s : Bank) (ds : List BDD) (z : Var) (pre : List Var) (a : Env) : BDD :=
  match s.words.find? (matchesAt s.core a) with
  | none => .leaf false
  | some c =>
    if matchesAt s.tail a c then .leaf true
    else if c s.j && !a s.j && a z then fixBits a pre (branch s ds c)
    else .leaf false

theorem attach_small (s : Bank) (live : Live ds xs) (z : Var) (pre : List Var) (a : Env) :
    Reduced (attach s ds z pre a) ∧ count [attach s ds z pre a] ≤ count ds := by
  unfold attach
  split
  · exact ⟨trivial,Nat.zero_le _⟩
  next c _ =>
    split
    · exact ⟨trivial,Nat.zero_le _⟩
    split
    · obtain ⟨rd,n⟩ := branch_small s live c
      obtain ⟨r,m,_⟩ := fixBits_spec a pre rd
      exact ⟨r,Nat.le_trans m n⟩
    exact ⟨trivial,Nat.zero_le _⟩

private theorem attach_eval (h : s.Loaded ds xs z τ σ) (live : Live ds xs) (hd : z ∈ pre)
    (incl : s.sel ⊆ pre) (a : Env) : eval (attach s ds z pre a) = slice s.output pre a := by
  funext b
  have core (v) (mv : v ∈ s.core) : mix pre a b v = a v := mix_left (incl (core_mem mv)) ..
  unfold attach slice
  cases hit : s.words.find? (matchesAt s.core a) with
  | none =>
    simp only [eval]
    apply Bool.eq_iff_iff.mpr
    constructor
    · intro t; contradiction
    intro t
    obtain ⟨c,m,e⟩ := output_core t
    exact False.elim (List.find?_eq_none.mp hit c m (match_iff.mpr
      (fun v mv => (core v mv).symm.trans (e v mv))))
  | some c =>
    have mc := List.mem_of_find?_eq_some hit
    have e := match_iff.mp (List.find?_some hit)
    have fixed : same s.core (mix pre a b) c := fun v mv => (core v mv).trans (e v mv)
    have tail_iff : same s.tail (mix pre a b) c ↔ matchesAt s.tail a c = true := by
      have eq (v) (mv : v ∈ s.tail) : mix pre a b v = a v :=
        mix_left (incl (List.mem_append_right _ mv)) ..
      rw [match_iff]
      exact ⟨fun u v mv => (eq v mv).symm.trans (u v mv),
        fun u v mv => (eq v mv).trans (u v mv)⟩
    have val := (fixBits_spec a pre (branch_small s live c).1).2.2 b
    rw [Bool.eq_iff_iff,h.good.at_word mc fixed,tail_iff,mix_left (incl s.marker),
      branch_eval h,gate,mix_left hd]
    simp only []
    split
    · next yes => simp [eval,yes]
    next miss =>
      split
      · next yes =>
          simp only [Bool.and_eq_true,Bool.not_eq_true'] at yes
          simp [miss,val,yes.1.1,yes.1.2,yes.2]
      next no =>
        simp only [Bool.and_eq_true,Bool.not_eq_true'] at no
        simp [miss,eval]
        grind


def expand (terminal : Env → BDD) : List Var → Env → BDD
  | [], a => terminal a
  | v::vs, a => ROBDD.mk v (expand terminal vs (assign a v false))
      (expand terminal vs (assign a v true))

private theorem expand_eval (terminal : Env → BDD) (pre : List Var) (a b : Env) :
    eval (expand terminal pre a) b = eval (terminal (mix pre b a)) b := by
  induction pre generalizing a with
  | nil =>
    have eq : mix [] b a = a := by funext i; simp [mix]
    rw [eq]; rfl
  | cons v vs ih =>
    have e : mix vs b (assign a v (b v)) = mix (v::vs) b a := by
      funext i
      by_cases eq : i = v <;> simp [mix,assign,eq]
    rw [expand,eval_mk,ih,ih,← e]
    cases b v <;> simp

theorem expand_reduced (terminal : Env → BDD) (red : ∀ a, Reduced (terminal a))
    (sorted : pre.Pairwise Before) (last : ∀ v ∈ pre, ∀ a, After v (terminal a)) (a : Env) :
    Reduced (expand terminal pre a) ∧
    ∀ u, (∀ v ∈ pre, Before u v) → (∀ a, After u (terminal a)) → After u (expand terminal pre a) := by
  induction pre generalizing a with
  | nil => exact ⟨red _,fun _ _ later => later a⟩
  | cons v vs ih =>
    obtain ⟨first,sorted⟩ := List.pairwise_cons.mp sorted
    have rest := ih sorted (fun i m => last i (List.mem_cons_of_mem _ m))
    have later (b) := (rest (assign a v b)).2 v first (last v List.mem_cons_self)
    rw [expand]
    exact ⟨mk_reduced (rest _).1 (rest _).1 (later _) (later _),
      fun _ lt _ => after_mk (lt _ List.mem_cons_self) (later _) (later _)⟩

private theorem mk_size (v : Var) (l r : BDD) :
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

private theorem expand_size (terminal : Env → BDD) {m : Nat}
    (bound : ∀ a, count [terminal a] ≤ m) (pre : List Var) (a : Env) :
    count [expand terminal pre a] + 1 ≤ 2^pre.length * (m+1) := by
  induction pre generalizing a with
  | nil => simpa [expand] using bound a
  | cons v vs ih =>
    rw [expand,List.length_cons,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc,Nat.two_mul]
    have l := ih (assign a v false)
    have r := ih (assign a v true)
    have t := mk_size v (expand terminal vs (assign a v false))
      (expand terminal vs (assign a v true))
    omega

/-- Expand the enable bit, old forest tags and selector variables in storage order.
No expansion is performed on the remaining data variables. -/
def root (s : Bank) (ds : List BDD) (z : Var) (pre : List Var) : BDD :=
  expand (attach s ds z pre) pre (fun _ => false)

theorem root_size (s : Bank) (live : Live ds xs) (z : Var) (pre : List Var) :
    count [s.root ds z pre] + 1 ≤ 2^pre.length * (count ds + 1) :=
  expand_size (attach s ds z pre) (fun a => (attach_small s live z pre a).2) pre _

theorem root_eval (h : s.Loaded ds xs z τ σ) (live : Live ds xs) (hd : z ∈ pre)
    (incl : s.sel ⊆ pre) : eval (s.root ds z pre) = s.output := by
  funext b
  rw [root,expand_eval,attach_eval h live hd incl,slice]
  apply congrArg s.output
  funext i
  by_cases m : i ∈ pre <;> simp [mix,m]

theorem attach_after (h : s.Loaded ds xs z τ σ) (live : Live ds xs) (hd : z ∈ pre)
    (incl : s.sel ⊆ pre) (perm : (pre ++ ys).Perm s.tests)
    (sorted : (pre ++ ys).Pairwise Before) :
    ∀ v ∈ pre, ∀ a, After v (attach s ds z pre a) := by
  have red (a) := (attach_small s live z pre a).1
  obtain ⟨_,_,before⟩ := List.pairwise_append.mp sorted
  intro v mv a
  cases eq : attach s ds z pre a with
  | leaf => trivial
  | node w l r stamp =>
    have rd := red a
    rw [eq] at rd
    have dep := (depends_node rd w).mpr (.inl rfl)
    rw [← eq] at dep
    change uses (eval _) _ at dep
    rw [attach_eval h live hd incl] at dep
    obtain ⟨used,out⟩ := slice_uses dep
    have mem := perm.mem_iff.mpr (h.good.output_local.mem used)
    exact before _ mv _ ((List.mem_append.mp mem).resolve_left out)

theorem root_spec (h : s.Loaded ds xs z τ σ) (live : Live ds xs) (hd : z ∈ pre)
    (incl : s.sel ⊆ pre) (perm : (pre ++ ys).Perm s.tests)
    (sorted : (pre ++ ys).Pairwise Before) :
    Reduced (s.root ds z pre) ∧ eval (s.root ds z pre) = s.output := by
  have red (a) := (attach_small s live z pre a).1
  have order := (List.pairwise_append.mp sorted).1
  have last := attach_after h live hd incl perm sorted
  exact ⟨(expand_reduced _ red order last _).1,root_eval h live hd incl⟩


/- The unshared tree matters for a serializer which uses structural
comparison. Bounding only distinct nodes would be insufficient. -/
open SelectTag (weight)

private theorem mk_weight (v : Var) (l r : BDD) :
    weight (ROBDD.mk v l r) ≤ 1 + weight l + weight r := by
  unfold ROBDD.mk
  split
  · omega
  exact Nat.le_refl _

theorem cofactor_weight (v : Var) (b : Bool) {d : BDD} (hd : Reduced d) :
    (∀ u, After u d → After u (cofactor v b d)) ∧
    weight (cofactor v b d) ≤ weight d := by
  induction d with
  | leaf a =>
    have eq : cofactor v b (.leaf a) = .leaf a :=
      canonical (cofactor_reduced _ _ hd) hd (cofactor_eval v b hd)
    simp [eq,After]
  | node w l r stamp il ir =>
    have ⟨_,_,al,ar,rl,rr⟩ := hd
    obtain ⟨left,li⟩ := il rl
    obtain ⟨right,ri⟩ := ir rr
    let lo := cofactor v b l
    let hi := cofactor v b r
    have eq : cofactor v b (.node w l r stamp) =
        if v = w then (if b then hi else lo) else ROBDD.mk w lo hi := by
      apply canonical (cofactor_reduced _ _ hd)
      · split
        · split
          · exact cofactor_reduced _ _ rr
          · exact cofactor_reduced _ _ rl
        · exact mk_reduced (cofactor_reduced _ _ rl) (cofactor_reduced _ _ rr)
            (left _ al) (right _ ar)
      · intro f
        rw [cofactor_eval _ _ hd,eval]
        by_cases ne : v = w
        · subst v
          cases b <;> simp [lo,hi,cofactor_eval _ _ rl,cofactor_eval _ _ rr,assign]
        · rw [if_neg ne,eval_mk,cofactor_eval _ _ rl,cofactor_eval _ _ rr]
          simp [assign,Ne.symm ne]
    rw [eq]
    constructor
    · intro u h
      split
      · split
        · exact right u (by cases r <;> first | trivial | exact Before.trans h ar)
        · exact left u (by cases l <;> first | trivial | exact Before.trans h al)
      · exact after_mk h (left _ al) (right _ ar)
    · change weight _ ≤ 1 + weight l + weight r
      change weight lo ≤ weight l at li
      change weight hi ≤ weight r at ri
      split
      · split <;> omega
      exact Nat.le_trans (mk_weight ..) (by omega)

theorem root_weight (s : Bank) (live : Live ds xs) (z : Var) (pre : List Var) {n : Nat}
    (le : ∀ d ∈ ds, weight d ≤ n) :
    weight (s.root ds z pre) + 1 ≤ 2^pre.length * (n+1) := by
  have fix (a : Env) (vs : List Var) (d : BDD) (rd : Reduced d) :
      weight (fixBits a vs d) ≤ weight d := by
    induction vs generalizing d with
    | nil => exact Nat.le_refl _
    | cons v vs ih => exact Nat.le_trans (ih _ (cofactor_reduced _ _ rd)) (cofactor_weight _ _ rd).2
  have small (a : Env) : weight (attach s ds z pre a) ≤ n := by
    unfold attach
    split
    · exact Nat.zero_le _
    next c _ =>
      split
      · exact Nat.zero_le _
      split
      · apply Nat.le_trans (fix a pre _ (branch_small s live c).1)
        unfold branch
        rcases pickRoot_mem s.tags c (cube s.tags) (ds ++ ds) with e|m
        · rw [e]; exact Nat.zero_le _
        exact le _ ((List.mem_append.mp m).elim id id)
      exact Nat.zero_le _
  suffices ∀ (vs : List Var) (a : Env), weight (expand (attach s ds z pre) vs a) + 1 ≤
      2^vs.length * (n+1) from this pre _
  intro vs
  induction vs with
  | nil => intro a; simpa [expand] using small a
  | cons v vs ih =>
    intro a
    rw [expand,List.length_cons,Nat.pow_succ,Nat.mul_comm _ 2,Nat.mul_assoc,Nat.two_mul]
    have l := ih (assign a v false)
    have r := ih (assign a v true)
    have t := mk_weight v (expand (attach s ds z pre) vs (assign a v false))
      (expand (attach s ds z pre) vs (assign a v true))
    omega

#print axioms root_weight
#print axioms root_spec
#print axioms root_size
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Bank
