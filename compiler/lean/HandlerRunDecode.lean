import HandlerRuns
import HandlerLinearBound
import HandlerSections

/-!
Every explicit occurrence of a compressed letter must decode the same
way. Record equalities between its symbolic lengths and choose a bounded
solution. Other letters appearing only inside variables can decode to
the empty word.
-/
namespace Risp.HandlerGroup.Recompress

private def rowsFor (f : Nat → Nat) (rs : List Run) (r : Run) :=
  (rs.filter (fun s => (s.2.map f).sum == (r.2.map f).sum)).map (fun s => (s.2,r.2))

private theorem bounded_lengths {f : Nat → Nat} (fixed : f 0 = 1) {rs : List Run} {n : Nat}
    (count : rs.length ≤ n) (width : ∀ r ∈ rs, r.2.length ≤ n) :
    ∃ g : Nat → Nat, g 0 = 1 ∧ (∀ i, g i ≤ linearBound (n*n) n) ∧
      ∀ s ∈ rs, ∀ r ∈ rs, (s.2.map f).sum = (r.2.map f).sum →
        (s.2.map g).sum = (r.2.map g).sum := by
  let cs := rs.flatMap (rowsFor f rs)
  have rowWidth : ∀ r, (rowsFor f rs r).length ≤ n := by
    intro r
    rw [rowsFor, List.length_map]
    exact Nat.le_trans (List.length_filter_le ..) count
  have nr : cs.length ≤ n*n :=
    Nat.le_trans (flat_size _ _ rowWidth _) (Nat.mul_le_mul_left n count)
  have row : ∀ p ∈ cs, (p.1.map f).sum = (p.2.map f).sum ∧
      p.1.length ≤ n ∧ p.2.length ≤ n := by
    intro p hp
    obtain ⟨r,hr,mem⟩ := List.mem_flatMap.mp hp
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp mem
    obtain ⟨hs',eq⟩ := List.mem_filter.mp hs
    exact ⟨eq_of_beq eq,width s hs',width r hr⟩
  obtain ⟨g,g0,eq,small⟩ := small_linear fixed (fun p hp => (row p hp).1)
    nr (fun p hp => (row p hp).2)
  refine ⟨g,g0,small,fun s hs r hr same => eq (s.2,r.2) ?_⟩
  exact List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨s,
    List.mem_filter.mpr ⟨hs,beq_iff_eq.mpr same⟩,rfl⟩⟩

private def decodeRun (f g : Nat → Nat) (rs : List Run) (a : Nat) : List Nat :=
  match rs.find? (fun s => runCode f s == a) with
  | none => []
  | some s => List.replicate (s.2.map g).sum s.1

private theorem decode_run {f g : Nat → Nat} {rs : List Run}
    (eq : ∀ s ∈ rs, ∀ r ∈ rs, (s.2.map f).sum = (r.2.map f).sum →
        (s.2.map g).sum = (r.2.map g).sum) {r : Run} (hr : r ∈ rs) :
    decodeRun f g rs (runCode f r) = List.replicate (r.2.map g).sum r.1 := by
  unfold decodeRun
  split
  · rename_i miss
    exact False.elim ((List.find?_eq_none.mp miss) r hr (by simp))
  · rename_i s hit
    have beq : (runCode f s == runCode f r) = true :=
      List.find?_some (p := fun t => runCode f t == runCode f r) hit
    have same := congrArg unpackPair (eq_of_beq beq)
    simp only [runCode, double, List.cons.injEq] at same
    rw [same.1,eq s (List.mem_of_find?_eq_some hit) r hr same.2.1]

private theorem run_size {g : Nat → Nat} {k : Nat} (small : ∀ i, g i ≤ k)
    (xs : List Nat) : (xs.map g).sum ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (small x)

theorem run_decode {f : Nat → Nat} (pos : ∀ i, 0 < f i) (fixed : f 0 = 1)
    (bufs : List (List Tag)) {n : Nat} (h : (bufs.map List.length).sum ≤ n) :
    ∃ (g : Nat → Nat) (D : Nat → List Nat), g 0 = 1 ∧
      (∀ i, g i ≤ linearBound (n*n) n) ∧
      (∀ a, (D a).length ≤ n * linearBound (n*n) n) ∧
      ∀ l ∈ bufs, (blocks (l.flatMap (repeatTag f))).flatMap D = l.flatMap (repeatTag g) := by
  let rs := bufs.flatMap groups
  have count : rs.length ≤ n := by
    simp only [rs, List.length_flatMap]
    exact Nat.le_trans (sum_le _ _ _ (fun l _ => groups_length l)) h
  have width : ∀ r ∈ rs, r.2.length ≤ n := by
    intro r hr
    obtain ⟨l,hl,m⟩ := List.mem_flatMap.mp hr
    exact Nat.le_trans (group_width m) (Nat.le_trans (bounded_mem List.length hl) h)
  obtain ⟨g,g0,small,eq⟩ := bounded_lengths fixed count width
  refine ⟨g,decodeRun f g rs,g0,small,?_,?_⟩
  · intro a
    unfold decodeRun
    split
    · exact Nat.zero_le _
    · rename_i r hit
      rw [List.length_replicate]
      exact Nat.le_trans (run_size small r.2)
        (Nat.mul_le_mul_right _ (width r (List.mem_of_find?_eq_some hit)))
  · intro l hl
    rw [blocks_group _ _ pos,List.flatMap_map,← groups_expand g l,
      List.flatMap_def,List.flatMap_def]
    apply congrArg List.flatten
    exact List.map_congr_left fun r hr => decode_run eq (List.mem_flatMap.mpr ⟨l,hl,hr⟩)

#print axioms run_decode
end Risp.HandlerGroup.Recompress
