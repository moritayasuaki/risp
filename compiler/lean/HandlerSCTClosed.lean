import HandlerSCTMatching

/-!
Test whether an ordering can avoid all decisions outside the input
roots. A test is eligible when every root supported by the remaining
tests has only terminal or existing children at this split. Removing
an eligible test preserves closure. If no test is eligible, the first
one from this remaining set forces an extra decision in any order.
The resulting dichotomy settles inputs with at most one extra node.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Closed

open Matching

def fresh (ds : List BDD) (e : BDD) := (label e).isSome && !ds.contains e

def obstructs (ds : List BDD) (xs : List Var) (v : Var) (d : BDD) :=
  let pair := cofactors v d
  (fresh ds pair.1 || fresh ds pair.2) && (support [d]).all xs.contains

def blocked (ds : List BDD) (xs : List Var) (v : Var) :=
  ds.any (obstructs ds xs v)

/-- Choose one forced new decision per possible first test of a stuck
set. If both children are new, either one witnesses that order. -/
def branch (ds : List BDD) (us : List Var) (v : Var) : Option BDD :=
  (ds.find? (obstructs ds us v)).map fun d =>
    let pair := cofactors v d
    if fresh ds pair.1 then pair.1 else pair.2

def branches (ds : List BDD) (us : List Var) :=
  us.filterMap (branch ds us)

inductive Outcome where
  | order (ys : List Var)
  | stuck (us : List Var)
  deriving Repr

/-- The fuel counts test removals. Each round scans the remaining
tests at most once and never branches after making its selection. -/
def peel (ds : List BDD) : Nat → List Var → Outcome
  | 0, xs => .order xs
  | k+1, xs =>
    match xs.find? (fun v => !blocked ds xs v) with
    | none => .stuck xs
    | some v =>
      match peel ds k (xs.erase v) with
      | .order ys => .order (v :: ys)
      | .stuck us => .stuck us

def solve (ds : List BDD) (xs : List Var) : Option Space.Result :=
  let r := (decisions ds).length
  let m := count ds
  if r < 2 ∨ r+1 < m then none else
  if r = m then some ⟨xs,m,0,0⟩ else
  match peel ds xs.length xs with
  | .order ys =>
    if Sparse.capped ds ys m = r then some ⟨ys,r,0,0⟩ else none
  | .stuck _ => some ⟨xs,m,0,0⟩

variable {ds es : List BDD} {d : BDD} {v : Var} {xs ys us : List Var}

private theorem scope (h : Reduced d) (v : Var) :
    v ∈ support [d] ↔ active v d = true := by
  have red : ∀ e ∈ [d], Reduced e := by simpa using h
  rw [support_iff red]
  simp [active,depends_iff h]

private theorem contained (h : Live ds xs) (hd : d ∈ ds) : support [d] ⊆ xs := by
  intro v mem
  have on := (scope (h.red d hd) v).mp mem
  exact (h.support v).mpr ⟨d,hd,(depends_iff (h.red _ hd) v).mpr (of_decide_eq_true on)⟩

private theorem blocked_iff :
    blocked ds xs v = true ↔
      ∃ d ∈ ds, (∃ b, fresh ds (cofactor v b d)) ∧ support [d] ⊆ xs := by
  simp only [blocked,obstructs,List.any_eq_true,Bool.and_eq_true_iff,Bool.or_eq_true_iff,Bool.exists_bool,
    List.all_eq_true,List.contains_iff_mem]
  rfl

private theorem branch_some (bad : blocked ds us v = true) :
    ∃ e, branch ds us v = some e := by
  obtain ⟨d,hd,ok⟩ := List.any_eq_true.mp bad
  unfold branch
  cases found : ds.find? (obstructs ds us v) with
  | some x => exact ⟨_,rfl⟩
  | none =>
    have off := List.find?_eq_none.mp found d hd
    simp [ok] at off

private theorem origin {e : BDD} (hit : branch ds us v = some e) :
    ∃ d ∈ ds, support [d] ⊆ us ∧ fresh ds e ∧ ∃ b, cofactor v b d = e := by
  obtain ⟨d,found,rfl⟩ := Option.map_eq_some_iff.mp hit
  have obs := List.find?_some found
  obtain ⟨one,scope⟩ := Bool.and_eq_true_iff.mp obs
  refine ⟨d,List.mem_of_find?_eq_some found,
    fun _ m => List.contains_iff_mem.mp (List.all_eq_true.mp scope _ m),?_⟩
  dsimp only
  split
  · rename_i lo
    exact ⟨lo,false,rfl⟩
  · rename_i miss
    exact ⟨(Bool.or_eq_true_iff.mp one).resolve_left miss,true,rfl⟩

theorem branches_length (ds : List BDD) (us : List Var) :
    (branches ds us).length ≤ us.length :=
  List.length_filterMap_le ..

theorem valid_child (h : Live ds xs) (mem : d ∈ branches ds us) :
    Live (d :: ds) xs ∧ (decisions (d :: ds)).length = (decisions ds).length + 1 := by
  obtain ⟨v,_,hit⟩ := List.mem_filterMap.mp mem
  obtain ⟨e,he,_,new,b,rfl⟩ := origin hit
  obtain ⟨node,miss⟩ := Bool.and_eq_true_iff.mp new
  have absent : cofactor v b e ∉ ds := by simpa using miss
  refine ⟨⟨List.nodup_cons.mpr ⟨absent,h.nd⟩,?_,h.once,?_⟩,?_⟩
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | old
    · exact cofactor_reduced _ _ (h.red _ he)
    · exact h.red _ old
  · intro w
    rw [h.support]
    constructor
    · rintro ⟨f,hf,dep⟩
      exact ⟨f,List.mem_cons_of_mem _ hf,dep⟩
    · rintro ⟨f,hf,dep⟩
      rcases List.mem_cons.mp hf with rfl | old
      · exact ⟨e,he,(depends_cofactor (h.red e he) v b w dep).2⟩
      · exact ⟨f,old,dep⟩
  · simp [decisions,node]

theorem child_size {m : Nat} (small : Space.Small m ds) (mem : d ∈ branches ds us) :
    count [d] ≤ m := by
  obtain ⟨v,_,hit⟩ := List.mem_filterMap.mp mem
  obtain ⟨e,he,_,_,b,rfl⟩ := origin hit
  exact Nat.le_trans (Space.cofactor_size v b (small.1 _ he)) (small.2 _ he)

private theorem not_leaf {b : Bool} (h : Reduced d)
    (node : (label (cofactor v b d)).isSome) : (label d).isSome := by
  cases d with
  | node => rfl
  | leaf t =>
    have eq : cofactor v b (.leaf t) = .leaf t := by
      apply canonical (cofactor_reduced _ _ h) h
      intro f
      rw [cofactor_eval _ _ h]
      rfl
    rw [eq] at node
    contradiction

def Safe (ds : List BDD) : List Var → Prop
  | [] => True
  | v :: vs => blocked ds (v :: vs) v = false ∧ Safe ds vs

theorem least (h : Live ds xs) : (decisions ds).length ≤ problem.cost ds xs := by
  rw [← paid_length]
  apply size_le (h.nd.filter _)
  intro d mem
  obtain ⟨hd,node⟩ := List.mem_filter.mp mem
  exact (paid_root h hd node).1

/-- Under a safe order every nonterminal residual is an input root
whose support fits in the current suffix. Splitting it preserves the
invariant, and every decision charged now leaves the budget. -/
private theorem upper (unique : ds.Nodup) (h : Live es xs) (ok : Safe ds xs)
    (roots : decisions es ⊆ decisions ds) :
    problem.cost es xs ≤ ((decisions ds).filter fun d => (support [d]).all xs.contains).length := by
  induction xs generalizing es with
  | nil => exact Nat.zero_le _
  | cons v vs ih =>
    obtain ⟨free,safe⟩ := ok
    have next : decisions (advance es v) ⊆ decisions ds := by
      intro e mem
      obtain ⟨he,node⟩ := List.mem_filter.mp mem
      obtain ⟨d,hd,b,rfl⟩ := (mem_advance h.red).mp he
      have initial := (List.mem_filter.mp (roots
        (List.mem_filter.mpr ⟨hd,not_leaf (h.red _ hd) node⟩))).1
      refine List.mem_filter.mpr ⟨?_,node⟩
      apply Classical.byContradiction
      intro miss
      have bad := (blocked_iff (v := v) (xs := v :: vs)).mpr
        ⟨d,initial,⟨b,by simp [fresh,node,miss]⟩,contained h hd⟩
      exact Bool.noConfusion (bad.symm.trans free)
    have tail := ih h.step safe next
    let current := (decisions ds).filter fun d => (support [d]).all (v :: vs).contains
    let flag := fun d => (support [d]).contains v
    have now : es.filter (active v) ⊆ current.filter flag := by
      intro d mem
      obtain ⟨hd,on⟩ := List.mem_filter.mp mem
      have node : (label d).isSome := by
        cases d with
        | node => rfl
        | leaf =>
          obtain ⟨f,ne⟩ := (depends_iff (h.red _ hd) v).mpr (of_decide_eq_true on)
          exact (ne rfl).elim
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨roots (List.mem_filter.mpr ⟨hd,node⟩),
        List.all_eq_true.mpr (fun _ m => List.contains_iff_mem.mpr (contained h hd m))⟩,
        List.contains_iff_mem.mpr ((scope (h.red _ hd) v).mpr on)⟩
    have later : ((decisions ds).filter fun d => (support [d]).all vs.contains) ⊆
        current.filter (fun d => !flag d) := by
      intro d mem
      obtain ⟨hd,sup⟩ := List.mem_filter.mp mem
      have inside : support [d] ⊆ vs :=
        fun _ m => List.contains_iff_mem.mp (List.all_eq_true.mp sup _ m)
      have miss : v ∉ support [d] := fun m => (List.nodup_cons.mp h.once).1 (inside m)
      exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨hd,
        List.all_eq_true.mpr (fun _ m => List.contains_iff_mem.mpr
          (List.mem_cons_of_mem _ (inside m)))⟩,by simp [flag,miss]⟩
    have sum := (List.filter_append_perm flag current).length_eq
    rw [List.length_append] at sum
    simp only [Problem.cost,problem_step]
    exact Nat.le_trans (Nat.add_le_add (size_le (h.nd.filter _) now)
      (Nat.le_trans tail (size_le ((unique.filter _).filter _) later))) (Nat.le_of_eq sum)

/-- Before the first remaining test in an arbitrary order, every
original root depending only on this set survives unchanged. That
test must therefore introduce an extra nonterminal child. -/
private theorem forced (h : Live es ys) (nonempty : us ≠ []) (sub : us ⊆ ys)
    (bad : ∀ v ∈ us, blocked ds us v) (present : ∀ d ∈ ds, support [d] ⊆ us → d ∈ es) :
    ∃ e ∈ branches ds us, e ∈ paid es ys ∧ e ∉ ds := by
  induction ys generalizing es with
  | nil =>
    cases us with
    | nil => contradiction
    | cons => exact (List.not_mem_nil (sub List.mem_cons_self)).elim
  | cons v vs ih =>
    rw [paid]
    by_cases chosen : v ∈ us
    · obtain ⟨e,found⟩ := branch_some (bad v chosen)
      obtain ⟨d,hd,inside,hit,b,rfl⟩ := origin found
      have child : cofactor v b d ∈ advance es v :=
        (mem_advance h.red).mpr ⟨d,present _ hd inside,b,rfl⟩
      have node := (Bool.and_eq_true_iff.mp hit).1
      exact ⟨_,List.mem_filterMap.mpr ⟨v,chosen,found⟩,
        List.mem_append.mpr (.inr (paid_root h.step child node).1),
        by simpa using (Bool.and_eq_true_iff.mp hit).2⟩
    · have fewer : us ⊆ vs := by
        intro w mem
        exact (List.mem_cons.mp (sub mem)).resolve_left (fun eq => chosen (eq ▸ mem))
      have survive : ∀ d ∈ ds, support [d] ⊆ us → d ∈ advance es v := by
        intro d hd inside
        have mem := present d hd inside
        have off : active v d = false := Bool.eq_false_iff.mpr fun on =>
          chosen (inside ((scope (h.red _ mem) v).mpr on))
        exact (mem_advance h.red).mpr ⟨d,mem,false,(cofactor_inactive (h.red _ mem) off false).symm⟩
      obtain ⟨e,mem,he,extra⟩ := ih h.step fewer survive
      exact ⟨e,mem,List.mem_append.mpr (.inr he),extra⟩

theorem stuck_lower (h : Live ds xs) (nonempty : us ≠ []) (sub : us ⊆ xs)
    (bad : ∀ v ∈ us, blocked ds us v) (p : ys.Perm xs) :
    (decisions ds).length + 1 ≤ problem.cost ds ys := by
  have live := h.perm p
  obtain ⟨e,_,he,out⟩ := forced live nonempty (List.Subset.trans sub p.symm.subset) bad
    (fun _ hd _ => hd)
  have absent : e ∉ decisions ds := fun mem => out (List.mem_filter.mp mem).1
  have nd := List.nodup_cons.mpr ⟨absent,h.nd.filter _⟩
  rw [← paid_length]
  apply size_le nd
  apply List.cons_subset.mpr
  refine ⟨he,?_⟩
  intro d mem
  obtain ⟨hd,node⟩ := List.mem_filter.mp mem
  exact (paid_root live hd node).1

def Certified (ds : List BDD) (xs : List Var) : Outcome → Prop
  | .order ys => ys.Perm xs ∧ Safe ds ys
  | .stuck us => us ≠ [] ∧ us ⊆ xs ∧ ∀ v ∈ us, blocked ds us v

theorem peel_spec (ds : List BDD) (xs : List Var) (k : Nat)
    (len : xs.length = k) : Certified ds xs (peel ds k xs) := by
  induction k generalizing xs with
  | zero =>
    have nil := List.length_eq_zero_iff.mp len
    subst xs
    exact ⟨.rfl,trivial⟩
  | succ k ih =>
    rw [peel]
    split
    · rename_i hit
      refine ⟨fun nil => by simp [nil] at len,List.Subset.refl _,?_⟩
      intro v mem
      have off := List.find?_eq_none.mp hit v mem
      simpa using off
    · rename_i v found
      have mem := List.mem_of_find?_eq_some found
      have free := List.find?_some found
      have next := ih (xs.erase v) (by rw [List.length_erase_of_mem mem,len]; rfl)
      split
      · rename_i ys order
        rw [order] at next
        obtain ⟨p,safe⟩ := next
        have all := (List.Perm.cons v p).trans (List.perm_cons_erase mem).symm
        refine ⟨all,?_⟩
        rw [Safe]
        refine ⟨Bool.eq_false_iff.mpr ?_,safe⟩
        intro blockedNow
        obtain ⟨d,hd,fresh,inside⟩ := blocked_iff.mp blockedNow
        have prev : blocked ds xs v := blocked_iff.mpr
          ⟨d,hd,fresh,List.Subset.trans inside all.subset⟩
        simp [prev] at free
      · rename_i us stop
        rw [stop] at next
        obtain ⟨ne,sub,stuck⟩ := next
        exact ⟨ne,List.Subset.trans sub List.erase_sublist.subset,stuck⟩

theorem stuck_sub (stuck : peel ds xs.length xs = .stuck us) :
    us ⊆ xs ∧ us.length ≤ xs.length := by
  suffices ∀ k xs, peel ds k xs = .stuck us → us.Sublist xs from
    ⟨(this _ _ stuck).subset,(this _ _ stuck).length_le⟩
  intro k
  induction k with
  | zero => intro xs eq; contradiction
  | succ k ih =>
    intro xs eq
    rw [peel] at eq
    split at eq
    · cases eq
      exact List.Sublist.refl _
    split at eq
    · contradiction
    · rename_i vs stop
      cases eq
      exact (ih _ stop).trans List.erase_sublist

theorem covers (h : Live ds xs) (p : ys.Perm xs)
    (stuck : peel ds xs.length xs = .stuck us) :
    ∃ d ∈ branches ds us, d ∈ paid ds ys := by
  have cert := peel_spec ds xs xs.length rfl
  rw [stuck] at cert
  obtain ⟨ne,sub,bad⟩ := cert
  obtain ⟨d,mem,he,_⟩ := forced (h.perm p) ne (List.Subset.trans sub p.symm.subset) bad
    (fun _ hd _ => hd)
  exact ⟨d,mem,he⟩

theorem success (h : Live ds xs) (ok : Safe ds xs) :
    problem.cost ds xs = (decisions ds).length :=
  Nat.le_antisymm (Nat.le_trans (upper h.nd h ok (List.Subset.refl _))
    (List.length_filter_le ..)) (least h)

theorem optimal (h : Live ds xs) (sorted : xs.Pairwise Before) {a : Space.Result}
    (found : solve ds xs = some a) :
    a.order.Perm xs ∧ a.cost = problem.cost ds a.order ∧
      (∀ ys, ys.Perm xs → a.cost ≤ problem.cost ds ys) ∧ a.work = 0 ∧ a.peak = 0 := by
  have base := baseline h sorted
  have cert := peel_spec ds xs xs.length rfl
  simp only [solve] at found
  split at found
  · contradiction
  rename_i room
  split at found
  · rename_i eq
    cases found
    exact ⟨.rfl,base.symm,fun _ p => eq ▸ least (h.perm p),rfl,rfl⟩
  split at found
  · rename_i order result
    rw [result] at cert
    obtain ⟨perm,safe⟩ := cert
    split at found
    · cases found
      exact ⟨perm,(success (h.perm perm) safe).symm,fun _ p => least (h.perm p),rfl,rfl⟩
    · contradiction
  · rename_i stuck result
    rw [result] at cert
    obtain ⟨nonempty,sub,bad⟩ := cert
    cases found
    exact ⟨.rfl,base.symm,fun _ p =>
      Nat.le_trans (by simp only; omega) (stuck_lower h nonempty sub bad p),rfl,rfl⟩

/-- When the input contains at most one extra decision, either the
peeling order attains the root count or the stuck set proves that the
extra decision is necessary. -/
theorem complete (h : Live ds xs) (sorted : xs.Pairwise Before)
    (few : count ds ≤ (decisions ds).length + 1)
    (many : 2 ≤ (decisions ds).length) : (solve ds xs).isSome = true := by
  have cert := peel_spec ds xs xs.length rfl
  have low := least h
  rw [baseline h sorted] at low
  simp only [solve,if_neg (show ¬ ((decisions ds).length < 2 ∨
    (decisions ds).length + 1 < count ds) by omega)]
  split
  · rfl
  split
  · rename_i order result
    rw [result] at cert
    obtain ⟨perm,safe⟩ := cert
    rw [Sparse.capped_eq,success (h.perm perm) safe,Nat.min_eq_right low,if_pos rfl]
    rfl
  · rfl

/-- A full pass over the candidates and every root in every round
bounds the number of comparisons even on an unsuccessful scan. -/
def probes (ds : List BDD) : Nat → List Var → Nat
  | 0, _ => 0
  | k+1, xs =>
    xs.length * ds.length + match xs.find? (fun v => !blocked ds xs v) with
    | none => 0
    | some v => probes ds k (xs.erase v)

theorem probe_bound (ds : List BDD) (k : Nat) (xs : List Var) :
    probes ds k xs ≤ k * (xs.length * ds.length) := by
  induction k generalizing xs with
  | zero => simp [probes]
  | succ k ih =>
    rw [probes,Nat.succ_mul,Nat.add_comm (_ * (_ * _))]
    apply Nat.add_le_add_left
    split
    · exact Nat.zero_le _
    · rename_i v found
      exact Nat.le_trans (ih (xs.erase v)) (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_right _ List.erase_sublist.length_le))

theorem resources (h : Live ds xs) :
    probes ds xs.length xs ≤ xs.length * (xs.length * ds.length) ∧
      ∀ d ∈ ds, ∀ v b, count [cofactor v b d] ≤ count ds := by
  refine ⟨probe_bound ..,?_⟩
  intro d hd v b
  exact Nat.le_trans (Space.cofactor_size v b (h.red _ hd)) (Space.size_mono hd)

#print axioms optimal
#print axioms complete
#print axioms resources
#print axioms valid_child
#print axioms covers
#print axioms child_size
#print axioms stuck_sub

end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Closed
