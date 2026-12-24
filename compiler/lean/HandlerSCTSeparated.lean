import HandlerSCTROBDD

/-!
Order-sensitive family. The first half of the flags and the second
half encode the same mask. A fixed slot order follows the first n
choices before seeing their mates, creating 2^n distinct residuals.
-/
namespace Risp.HandlerGroup.SizeChange.Separated
open ROBDD

def flag (n mask i : Nat) : Arc :=
  some (if mask.testBit (if i < n then i else i-n) then 1 else i+2, false)

def graph (n mask : Nat) : Graph :=
  ⟨"f","f",some (0,true) :: some (1,false) :: (List.range (2*n)).map (flag n mask)⟩

def base (n : Nat) : List Graph :=
  graph n 0 :: (List.range n).map (fun i => graph n (2^i))

theorem lookup (n x i : Nat) (hi : i < 2*n) :
    (graph n x).arcs[i+2]? = some (flag n x i) := by
  simp [graph,List.getElem?_range hi]

theorem union (n a b : Nat) :
    compose (graph n a) (graph n b) = graph n (a ||| b) := by
  have same : ((List.range (2*n)).map (flag n b)).map (follow (graph n a).arcs) =
      (List.range (2*n)).map (flag n (a ||| b)) := by
    rw [List.map_map]
    apply List.map_inj_left.mpr
    intro i hi
    cases h : b.testBit (if i < n then i else i-n)
    · simp [flag,h,follow,lookup n a i (List.mem_range.mp hi)]
    · simp [flag,h,follow,graph]
  simp only [compose,graph,List.map_cons] at same ⊢
  rw [same]
  rfl

private theorem build (n x k : Nat) (le : k ≤ n) :
    graph n (x % 2^k) ∈ saturate (base n) := by
  induction k with
  | zero => simpa [Nat.mod_one] using (mem_saturate (base := base n) List.mem_cons_self)
  | succ k ih =>
    let next := if x.testBit k then 2^k else 0
    have split : x % 2^(k+1) = x % 2^k ||| next := by
      apply Nat.eq_of_testBit_eq
      intro i
      rcases Nat.lt_trichotomy i k with lt | rfl | gt
      · cases bit : x.testBit k <;> simp [Nat.testBit_mod_two_pow,lt,
          show i < k+1 by omega,next,bit,show k ≠ i by omega]
      · cases bit : x.testBit i <;> simp [Nat.testBit_mod_two_pow,next,bit]
      · cases bit : x.testBit k <;> simp [Nat.testBit_mod_two_pow,
          show ¬i < k+1 by omega,show ¬i < k by omega,next,bit,show k ≠ i by omega]
    rw [split,← union]
    refine saturate_closed _ (ih (by omega)) (mem_saturate ?_) rfl
    unfold next
    split
    · exact .tail _ (List.mem_map.mpr ⟨k,List.mem_range.mpr le,rfl⟩)
    · exact List.mem_cons_self

/-- The nonempty path closure consists of precisely the bounded masks. -/
theorem exact_masks (n : Nat) (g : Graph) :
    g ∈ saturate (base n) ↔ ∃ x, x < 2^n ∧ g = graph n x := by
  constructor
  · refine saturate_induction (base := base n)
      (P := fun h => ∃ x, x < 2^n ∧ h = graph n x) ?_ ?_ g
    · intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · exact ⟨0,Nat.two_pow_pos _,rfl⟩
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp tail
        exact ⟨_,Nat.pow_lt_pow_right (by decide) (List.mem_range.mp hi),rfl⟩
    · rintro a b ⟨x,hx,rfl⟩ ⟨y,hy,rfl⟩ _
      exact ⟨_,Nat.or_lt_two_pow hx hy,union n x y⟩
  · rintro ⟨x,hx,rfl⟩
    simpa only [Nat.mod_eq_of_lt hx] using build n x n (Nat.le_refl _)

theorem safe (n : Nat) : (saturate (base n)).all passes = true := by
  apply List.all_eq_true.mpr
  intro g hg
  obtain ⟨_,_,rfl⟩ := (exact_masks n g).mp hg
  simp [← Frontier.check_eq,Frontier.check,graph,Frontier.fixed]

private theorem by_bits {n x y : Nat} (hx : x < 2^n) (hy : y < 2^n)
    (bits : ∀ i < n, x.testBit i = y.testBit i) : x = y := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · exact bits i hi
  · have le := Nat.pow_le_pow_right (n := 2) (by decide) (Nat.le_of_not_gt hi)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hx le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le hy le)]

theorem incomparable {n x y : Nat} (hx : x < 2^n) (hy : y < 2^n)
    (sub : Sub (graph n x) (graph n y)) : x = y := by
  apply by_bits hx hy
  intro i hi
  have atSlot := lookup n x i (by omega)
  simp only [flag,if_pos hi] at atSlot
  obtain ⟨_,hit,_⟩ := sub.arc (k := if x.testBit i then 1 else i+2)
    (s := false) atSlot
  rw [lookup n y i (by omega)] at hit
  cases p : x.testBit i <;> cases q : y.testBit i <;>
    simp [flag,hi,p,q] at hit ⊢

theorem exact_paths {n : Nat} {s : Table} (ok : ROBDD.optimize (base n) = some s)
    (g : Graph) : Member s g ↔ g ∈ saturate (base n) := by
  have sound (b : Graph) (hb : Member s b) :=
    generators_subset (base n) (((ROBDD.result ok).2 b).mp hb)
  refine ⟨sound g,fun hg => ?_⟩
  obtain ⟨x,hx,rfl⟩ := (exact_masks n g).mp hg
  obtain ⟨a,ha,sub⟩ := ROBDD.covers_loops ok hg rfl
  obtain ⟨y,hy,rfl⟩ := (exact_masks n a).mp (sound a ha)
  exact incomparable hy hx sub ▸ ha

theorem semantics {n : Nat} {s : Table} (ok : ROBDD.optimize (base n) = some s)
    (v : Var → Bool) :
    eval (s.root (key (graph n 0))) v = true ↔
      ∃ x, x < 2^n ∧ Accept (fun i a => v (i,a)) 0 (graph n x).arcs := by
  change eval (s.root (key (graph n 0))) (Layout.natural.pull v) = true ↔ _
  rw [(ROBDD.result ok).1.query]
  constructor
  · rintro ⟨g,hg,_,sat⟩
    obtain ⟨x,hx,rfl⟩ := (exact_masks n g).mp ((exact_paths ok g).mp hg)
    exact ⟨x,hx,sat⟩
  · rintro ⟨x,hx,sat⟩
    exact ⟨graph n x, (exact_paths ok _).mpr ((exact_masks n _).mpr ⟨x,hx,rfl⟩),
      by simp [key,graph],sat⟩

/-- Follow exactly the decisions whose positions precede a cut. -/
def residual (cut : Nat) (p : Var → Bool) : BDD → BDD
  | .leaf b => .leaf b
  | d@(.node v l r _) =>
    if v.1 < cut then if p v then residual cut p r else residual cut p l else d

private def mix (cut : Nat) (p q : Var → Bool) (v : Var) :=
  if v.1 < cut then p v else q v

private theorem after_eval {cut : Nat} {u : Var} {d : BDD} (rd : Reduced d) (h : After u d)
    (bound : cut ≤ u.1) (p q : Var → Bool) : eval d (mix cut p q) = eval d q := by
  induction d generalizing u with
  | leaf => rfl
  | node v l r stamp il ir =>
    obtain ⟨_,_,al,ar,rl,rr⟩ := rd
    have le : cut ≤ v.1 := by
      have before : Before u v := h
      unfold Before at before
      omega
    rw [eval,eval,il rl al le,ir rr ar le,mix,if_neg (Nat.not_lt.mpr le)]

theorem residual_eval (cut : Nat) (p q : Var → Bool) {d : BDD} (rd : Reduced d) :
    eval (residual cut p d) q = eval d (mix cut p q) := by
  induction d with
  | leaf => rfl
  | node v l r stamp il ir =>
    obtain ⟨_,_,al,ar,rl,rr⟩ := rd
    rw [residual,eval,mix]
    by_cases before : v.1 < cut
    · rw [if_pos before,if_pos before]
      split
      · exact ir rr
      · exact il rl
    · have le := Nat.le_of_not_gt before
      rw [if_neg before,if_neg before,eval,after_eval rl al le,after_eval rr ar le]

/-- Leave at least one decision for the empty mask family as well. -/
private def cutAt (n : Nat) := if n = 0 then 0 else n+2

private def probe (n x : Nat) (v : Var) :=
  decide ((graph n x).arcs[v.1]? = some v.2)

private theorem same_bit {n x y i : Nat} (eq : flag n x i = flag n y i) :
    x.testBit (if i < n then i else i-n) = y.testBit (if i < n then i else i-n) := by
  cases p : x.testBit (if i < n then i else i-n) <;>
    cases q : y.testBit (if i < n then i else i-n) <;> simp [flag,p,q] at eq ⊢

/-- Pairwise equality is the only compatible way to combine halves.
Each first half therefore requires its own residual. -/
private theorem distinguish {n x y : Nat} {s : Table} (ok : ROBDD.optimize (base n) = some s)
    (hx : x < 2^n) (hy : y < 2^n) :
    eval (residual (cutAt n) (probe n x) (s.root (key (graph n 0)))) (probe n y) = true ↔
      x = y := by
  rw [residual_eval _ _ _ ((ROBDD.result ok).1.reduced _),semantics ok]
  constructor
  · rintro ⟨z,_,sat⟩
    apply by_bits hx hy
    intro i hi
    have slots := (Accept.iff_lookup _ _).mp sat
    have left := slots (i+2) _ (lookup n z i (by omega))
    have right := slots (n+i+2) _ (lookup n z (n+i) (by omega))
    have l : i+2 < cutAt n := by unfold cutAt; split <;> omega
    have r : ¬ n+i+2 < cutAt n := by unfold cutAt; split <;> omega
    simp only [mix,l,r,if_true,if_false,probe,decide_eq_true_eq,
      lookup n x i (by omega),lookup n y (n+i) (by omega),Option.some.injEq] at left right
    have a := same_bit left
    have b := same_bit right
    rw [if_pos hi] at a
    rw [if_neg (show ¬ n+i < n by omega),Nat.add_sub_cancel_left] at b
    exact a.trans b.symm
  · rintro rfl
    exact ⟨x,hx,by
      simp only [mix,ite_self]
      exact (exact_iff _ _ rfl).mpr rfl⟩

private theorem rejects_empty {n : Nat} {s : Table} (ok : ROBDD.optimize (base n) = some s)
    (x : Nat) :
    eval (residual (cutAt n) (probe n x) (s.root (key (graph n 0)))) (fun _ => false) ≠ true := by
  rw [residual_eval _ _ _ ((ROBDD.result ok).1.reduced _)]
  intro accepted
  obtain ⟨y,_,sat⟩ := (semantics ok _).mp accepted
  have idx : cutAt n < (graph n y).arcs.length := by
    simp only [graph,List.length_cons,List.length_map,List.length_range]
    unfold cutAt
    split <;> omega
  have hit := (Accept.iff_lookup _ _).mp sat _ _ (List.getElem?_eq_getElem idx)
  simp [mix] at hit

/-- A terminal needs no space in the executable node count. -/
private def Marked (seen : Std.HashSet BDD) : BDD → Prop
  | .leaf _ => True
  | d@(.node ..) => d ∈ seen

private def Closed (seen : Std.HashSet BDD) : Prop :=
  ∀ v l r stamp, Marked seen (.node v l r stamp) → Marked seen l ∧ Marked seen r

private structure Added (old new : Std.HashSet BDD) (root : BDD) : Prop where
  keeps : ∀ d, Marked old d → Marked new d
  rootSeen : Marked new root
  children : ∀ v l r stamp, Marked new (.node v l r stamp) →
    Marked old (.node v l r stamp) ∨ Marked new l ∧ Marked new r

private theorem unchanged {seen d} (h : Marked seen d) : Added seen seen d :=
  ⟨fun _ a => a,h,fun _ _ _ _ h => .inl h⟩

private theorem marked_insert (seen : Std.HashSet BDD) (a d : BDD) (h : Marked seen d) :
    Marked (seen.insert a) d := by
  cases d with
  | leaf => trivial
  | node => exact Std.HashSet.mem_insert.mpr (.inr h)

private theorem collect_spec (d : BDD) (xs : Std.HashSet BDD) : Added xs (collect xs d) d := by
  induction d generalizing xs with
  | leaf b => exact unchanged (show Marked xs (.leaf b) from trivial)
  | node v l r stamp il ir =>
    rw [collect]
    split
    · exact unchanged (by assumption)
    · let d := BDD.node v l r stamp
      have left := il (xs.insert d)
      have right := ir (collect (xs.insert d) l)
      have both (a) (h : Marked (xs.insert d) a) := right.keeps _ (left.keeps _ h)
      refine ⟨fun a h => both a (marked_insert _ _ a h),
        both d (Std.HashSet.mem_insert.mpr (.inl (by simp [d]))),?_⟩
      intro w a b s hit
      rcases right.children _ _ _ _ hit with mid | found
      · rcases left.children _ _ _ _ mid with prior | ⟨ha,hb⟩
        · rcases Std.HashSet.mem_insert.mp prior with eq | before
          · have same : d = .node w a b s := beq_iff_eq.mp eq
            unfold d at same
            cases same
            exact .inr ⟨right.keeps _ left.rootSeen,right.rootSeen⟩
          · exact .inl before
        · exact .inr ⟨right.keeps _ ha,right.keeps _ hb⟩
      · exact .inr found

private theorem marked_fold (items : List (Key × BDD)) (xs : Std.HashSet BDD)
    (closed : Closed xs) :
    let out := items.foldl (fun acc i => collect acc i.2) xs
    Closed out ∧ (∀ d, Marked xs d → Marked out d) ∧ ∀ i ∈ items, Marked out i.2 := by
  induction items generalizing xs with
  | nil => exact ⟨closed,fun _ h => h,by simp⟩
  | cons p ps ih =>
    have spec := collect_spec p.2 xs
    have valid : Closed (collect xs p.2) := by
      intro v l r s hit
      rcases spec.children _ _ _ _ hit with old | new
      · obtain ⟨hl,hr⟩ := closed v l r s old
        exact ⟨spec.keeps _ hl,spec.keeps _ hr⟩
      · exact new
    obtain ⟨ok,keep,each⟩ := ih _ valid
    refine ⟨ok,fun d h => keep d (spec.keeps d h),?_⟩
    intro i hi
    rcases List.mem_cons.mp hi with rfl | old
    · exact keep _ spec.rootSeen
    · exact each i old

private theorem marked_residual {xs : Std.HashSet BDD} {d : BDD} (closed : Closed xs)
    (h : Marked xs d) (cut : Nat) (p : Var → Bool) : Marked xs (residual cut p d) := by
  induction d with
  | leaf => trivial
  | node v l r stamp ihl ihr =>
    obtain ⟨hl,hr⟩ := closed v l r stamp h
    rw [residual]
    split
    · split
      · exact ihr hr
      · exact ihl hl
    · exact h

/-- Distinguishable suffix languages force distinct reachable decisions.
The bound is on the executable count after sharing across all roots. -/
theorem lower_bound {n : Nat} {s : Table} (ok : ROBDD.optimize (base n) = some s) :
    2^n ≤ s.nodeCount := by
  let k := key (graph n 0)
  let rest := fun x => residual (cutAt n) (probe n x) (s.root k)
  let xs := s.data.toList.foldl (fun acc i => collect acc i.2) (∅ : Std.HashSet BDD)
  obtain ⟨closed,_,marked⟩ := marked_fold s.data.toList ∅
    (fun _ _ _ _ h => False.elim (Std.HashSet.not_mem_empty h))
  have root : Marked xs (s.root k) := by
    rw [Table.root,Std.HashMap.getD_eq_getD_getElem?]
    cases hit : s.data[k]? with
    | none => trivial
    | some d => exact marked (k,d) (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr hit)
  have agrees (x y : Nat) (hx : x < 2^n) (hy : y < 2^n) :
      eval (rest x) (probe n y) = true ↔ x = y := distinguish ok hx hy
  have once : ((List.range (2^n)).map rest).Nodup := by
    apply List.pairwise_map.mpr
    refine List.nodup_range.imp_of_mem ?_
    intro x y hx hy ne eq
    have use := (agrees y y (List.mem_range.mp hy) (List.mem_range.mp hy)).mpr rfl
    rw [← eq] at use
    exact ne ((agrees x y (List.mem_range.mp hx) (List.mem_range.mp hy)).mp use)
  have sub : (List.range (2^n)).map rest ⊆ xs.toList := by
    intro d hd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
    apply Std.HashSet.mem_toList.mpr
    have positive := (agrees x x (List.mem_range.mp hx) (List.mem_range.mp hx)).mpr rfl
    have negative : eval (rest x) (fun _ => false) ≠ true := rejects_empty ok x
    have counted : Marked xs (rest x) := marked_residual closed root _ _
    generalize rest x = d at positive negative counted ⊢
    cases d with
    | leaf b => exact False.elim (negative positive)
    | node => exact counted
  rw [Table.nodeCount,Std.HashMap.fold_eq_foldl_toList]
  change 2^n ≤ xs.size
  simpa using size_le once sub

theorem fixed (n : Nat) :
    ∃ s, ROBDD.optimize (base n) = some s ∧ 2^n ≤ s.nodeCount := by
  have yes : (ROBDD.optimize (base n)).isSome = true := by rw [ROBDD.optimize_eq,safe]
  obtain ⟨s,ok⟩ := Option.isSome_iff_exists.mp yes
  exact ⟨s,ok,lower_bound ok⟩

#print axioms exact_masks
#print axioms safe
#print axioms semantics
#print axioms lower_bound
#print axioms fixed
end Risp.HandlerGroup.SizeChange.Separated
