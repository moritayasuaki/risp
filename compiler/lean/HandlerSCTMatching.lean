import HandlerSCTCapped

/-!
Every distinct nonterminal root costs a decision. At its first active
test it can also force payment for a decision outside the root set.
Compute possible top variables of one such child for each possible
first test. Disjoint sets of these variables certify distinct payments.
On a forest of pairwise conjunctions the sets are the endpoints of
edges. Selecting leaf edges first also suggests a good variable order.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Matching

def label : BDD → Option Var
  | .leaf _ => none
  | .node v .. => some v

def decisions (ds : List BDD) := ds.filter fun d => (label d).isSome

def extra (ds : List BDD) (d : BDD) := if ds.contains d then none else label d

/-- The test may be skipped when the function does not depend on it.
If an active test can avoid all new children, discard this root's claim. -/
def claim (ds : List BDD) (d : BDD) : List Var → Option (List Var)
  | [] => some []
  | v :: vs =>
    let pair := cofactors v d
    if pair.1 = pair.2 then claim ds d vs
    else
      match extra ds pair.1 <|> extra ds pair.2 with
      | none => none
      | some w => (claim ds d vs).map (w :: ·)

def claims (ds : List BDD) (xs : List Var) :=
  (decisions ds).filterMap (fun d => claim ds d xs)

/-- Prefer a variable occurring in only one claim. A component with no
leaf can still yield a useful certificate by taking any claim. -/
def leaf? (xs : List Var) (bs : List (List Var)) :=
  xs.find? fun v => bs.countP (fun b => b.contains v) == 1

def select (bs : List (List Var)) : Option Var → Option (List Var)
  | none => bs.head?
  | some v => bs.find? (fun b => b.contains v)

def pack (xs : List Var) : Nat → List (List Var) → List Var
  | 0, _ => []
  | k+1, bs =>
    let leaf := leaf? xs bs
    match select bs leaf with
    | none => []
    | some b =>
      match b.find? (fun v => some v != leaf) <|> b.head? with
      | none => []
      | some w => w :: pack xs k (bs.filter (fun c => !c.any b.contains))

def late (ds : List BDD) (xs : List Var) :=
  let bs := claims ds xs
  pack xs bs.length bs

def candidate (xs vs : List Var) :=
  xs.filter (fun v => !vs.contains v) ++ xs.filter vs.contains

def solve (ds : List BDD) (xs : List Var) : Option Space.Result :=
  let r := (decisions ds).length
  if 2*r < xs.length then none else
  let vs := late ds xs
  let lower := r + vs.length
  let m := count ds
  if lower = m then some ⟨xs,m,0,0⟩ else
  let ys := candidate xs vs
  if Sparse.capped ds ys m = lower then some ⟨ys,lower,0,0⟩ else none

variable {ds : List BDD} {xs ys : List Var} {d : BDD}

/-- Proof-only list of functions paid for at all levels, expressed
in the input order so equality is independent of the order tried. -/
def paid (ds : List BDD) : List Var → List BDD
  | [] => []
  | v :: vs => ds.filter (active v) ++ paid (advance ds v) vs

theorem paid_length (ds : List BDD) (xs : List Var) :
    (paid ds xs).length = problem.cost ds xs := by
  induction xs generalizing ds with
  | nil => rfl
  | cons v vs ih => simp only [paid,List.length_append,ih,Problem.cost,problem_step]

theorem paid_root (h : Live ds xs) (mem : d ∈ ds) (node : (label d).isSome) :
    d ∈ paid ds xs ∧ ∃ v ∈ xs, active v d = true ∧
      ∀ b, (label (cofactor v b d)).isSome → cofactor v b d ∈ paid ds xs := by
  induction xs generalizing ds d with
  | nil =>
    cases d with
    | leaf => contradiction
    | node v l r stamp =>
      have dep := (depends_node (h.red _ mem) v).mpr (.inl rfl)
      exact False.elim (List.not_mem_nil ((h.support v).mpr ⟨_,mem,dep⟩))
  | cons v vs ih =>
    rw [paid]
    have child (b : Bool) : cofactor v b d ∈ advance ds v :=
      (mem_advance h.red).mpr ⟨d,mem,b,rfl⟩
    cases on : active v d with
    | true =>
      refine ⟨List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨mem,on⟩)),
        v,List.mem_cons_self,on,?_⟩
      exact fun b nb => List.mem_append.mpr (.inr (ih h.step (child b) nb).1)
    | false =>
      have next := child false
      rw [cofactor_inactive (h.red _ mem) on false] at next
      obtain ⟨root,w,hw,act,all⟩ := ih h.step next node
      exact ⟨List.mem_append.mpr (.inr root),w,List.mem_cons_of_mem _ hw,act,
        fun b nb => List.mem_append.mpr (.inr (all b nb))⟩

private theorem claim_spec {v : Var} (ok : claim ds d xs = some ys)
    (mem : v ∈ xs) (on : active v d = true) :
    ∃ b w, w ∈ ys ∧ extra ds (cofactor v b d) = some w := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons u us ih =>
    change (if cofactor u false d = cofactor u true d then claim ds d us else
      match extra ds (cofactor u false d) <|> extra ds (cofactor u true d) with
      | none => none
      | some w => (claim ds d us).map (w :: ·)) = some ys at ok
    split at ok
    · rename_i eq
      apply ih ok
      exact (List.mem_cons.mp mem).resolve_left fun same => by simp [active,same,eq] at on
    split at ok
    · contradiction
    rename_i w hit
    obtain ⟨zs,next,rfl⟩ := Option.map_eq_some_iff.mp ok
    rcases List.mem_cons.mp mem with rfl | tail
    · cases lo : extra ds (cofactor v false d) with
      | none => exact ⟨true,w,List.mem_cons_self,by simpa [lo] using hit⟩
      | some x =>
        have eq : x = w := by simpa [lo] using hit
        exact ⟨false,w,List.mem_cons_self,by rw [lo,eq]⟩
    · obtain ⟨b,x,hx,found⟩ := ih next tail
      exact ⟨b,x,List.mem_cons_of_mem _ hx,found⟩

private theorem select_mem {bs : List (List Var)} {leaf : Option Var}
    (hit : select bs leaf = some ys) : ys ∈ bs := by
  cases leaf with
  | none =>
    cases bs with
    | nil => contradiction
    | cons => simp only [select,List.head?_cons,Option.some.injEq] at hit; exact hit ▸ List.mem_cons_self
  | some v => exact List.mem_of_find?_eq_some hit

/-- Any list hitting all the claims costs at least one position for
each disjoint claim selected by the algorithm. -/
theorem pack_bound (xs : List Var) (k : Nat) (bs : List (List Var)) (zs : List Var)
    (hit : ∀ b ∈ bs, ∃ w ∈ b, w ∈ zs) :
    (pack xs k bs).length ≤ zs.length := by
  induction k generalizing bs zs with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    rw [pack]
    split
    · exact Nat.zero_le _
    rename_i b chosen
    split
    · exact Nat.zero_le _
    obtain ⟨v,hv,paid⟩ := hit b (select_mem chosen)
    have less : (zs.filter fun w => !b.contains w).length < zs.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨v,paid,by simp [hv]⟩
    rw [List.length_cons]
    refine Nat.lt_of_le_of_lt (ih _ _ ?_) less
    intro c hc
    obtain ⟨hc,absent⟩ := List.mem_filter.mp hc
    obtain ⟨w,hw,hw'⟩ := hit c hc
    have off := List.any_eq_false.mp (Bool.not_eq_true' _ |>.mp absent) w hw
    exact ⟨w,hw,List.mem_filter.mpr ⟨hw',by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr off⟩⟩

/-- Distinct roots and the additional decisions forced by disjoint
claims cannot refer to the same paid functions. -/
theorem lower (h : Live ds xs) (p : ys.Perm xs) :
    (decisions ds).length + (late ds xs).length ≤ problem.cost ds ys := by
  let costs := paid ds ys
  let rest := costs.filter fun d => !ds.contains d
  have first : (decisions ds).length ≤ (costs.filter ds.contains).length := by
    apply size_le (h.nd.filter _)
    intro d hd
    obtain ⟨mem,node⟩ := List.mem_filter.mp hd
    exact List.mem_filter.mpr ⟨(paid_root (h.perm p) mem node).1,List.contains_iff_mem.mpr mem⟩
  have hit : ∀ b ∈ claims ds xs, ∃ w ∈ b, w ∈ rest.filterMap label := by
    intro b hb
    obtain ⟨d,hd,ok⟩ := List.mem_filterMap.mp hb
    obtain ⟨mem,node⟩ := List.mem_filter.mp hd
    obtain ⟨_,v,hv,on,children⟩ := paid_root (h.perm p) mem node
    obtain ⟨c,w,hw,new⟩ := claim_spec ok (p.subset hv) on
    unfold extra at new
    split at new
    · contradiction
    rename_i miss
    have pay := children c (by simp [new])
    exact ⟨w,hw,List.mem_filterMap.mpr ⟨_,List.mem_filter.mpr ⟨pay,by rw [Bool.not_eq_true']; exact Bool.eq_false_iff.mpr miss⟩,new⟩⟩
  have more : (late ds xs).length ≤ rest.length :=
    Nat.le_trans (pack_bound xs _ _ _ hit) (List.length_filterMap_le _ _)
  have len := (List.filter_append_perm ds.contains costs).length_eq
  rw [List.length_append] at len
  rw [← paid_length,← len]
  exact Nat.add_le_add first more

theorem candidate_perm (xs vs : List Var) : (candidate xs vs).Perm xs :=
  List.perm_append_comm.trans (List.filter_append_perm vs.contains xs)

theorem optimal (h : Live ds xs) (sorted : xs.Pairwise Before) {a : Space.Result}
    (found : solve ds xs = some a) :
    a.order.Perm xs ∧ a.cost = problem.cost ds a.order ∧
      (∀ ys, ys.Perm xs → a.cost ≤ problem.cost ds ys) ∧ a.work = 0 ∧ a.peak = 0 := by
  have base := baseline h sorted
  have bound := lower h (List.Perm.refl xs)
  simp only [solve] at found
  split at found
  · contradiction
  split at found
  · rename_i eq
    cases found
    exact ⟨.rfl,base.symm,fun _ p => eq ▸ lower h p,rfl,rfl⟩
  rename_i ne
  split at found
  · rename_i eq
    cases found
    rw [Sparse.capped_eq] at eq
    exact ⟨candidate_perm ..,by simp only; omega,fun _ p => lower h p,rfl,rfl⟩
  · contradiction

theorem claim_length (ok : claim ds d xs = some ys) : ys.length ≤ xs.length := by
  induction xs generalizing ys with
  | nil => simp [claim] at ok; simp [← ok]
  | cons v vs ih =>
    rw [claim] at ok
    split at ok
    · exact Nat.le_succ_of_le (ih ok)
    split at ok
    · contradiction
    obtain ⟨ws,eq,rfl⟩ := Option.map_eq_some_iff.mp ok
    exact Nat.succ_le_succ (ih eq)

theorem pack_length (xs : List Var) (k : Nat) (bs : List (List Var)) :
    (pack xs k bs).length ≤ k := by
  induction k generalizing bs with
  | zero => exact Nat.le_refl _
  | succ k ih =>
    rw [pack]
    split
    · exact Nat.zero_le _
    split
    · exact Nat.zero_le _
    exact Nat.succ_le_succ (ih _)

/-- At most one claim per distinct nonterminal root, at most one
variable per possible first test in each claim, at most one selection
per claim. No BDDs are retained in the certificate itself. -/
theorem resources (ds : List BDD) (xs : List Var) :
    let bs := claims ds xs
    bs.length ≤ (decisions ds).length ∧
      (∀ b ∈ bs, b.length ≤ xs.length) ∧ (late ds xs).length ≤ bs.length := by
  refine ⟨List.length_filterMap_le ..,?_,pack_length ..⟩
  intro b mem
  obtain ⟨d,_,ok⟩ := List.mem_filterMap.mp mem
  exact claim_length ok

#print axioms lower
#print axioms optimal
#print axioms resources
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Matching
