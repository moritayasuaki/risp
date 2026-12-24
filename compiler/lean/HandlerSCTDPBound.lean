import HandlerSCTDP
import HandlerSCTPowerset

/-!
Count work in the actual memoized search. Each call either hits the
cache or adds one fresh key after all children have finished. Each
expanded key pays for at most one transition per unplaced variable.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.DP

private def calls (w : Work) := w.expanded + w.hits + w.pruned

/-- An invocation with `budget` incoming edges keeps every old key and
adds only sublists of `xs` with at most `depth` elements. Its calls,
including skipped choices, are charged to the incoming edges and
`width` outgoing edges per expansion. -/
private structure Bounds (width : Nat) (xs : List Var) (depth budget : Nat)
    (w u : Work) : Prop where
  keep : ∀ k ∈ w.memo, k ∈ u.memo
  keys : ∀ k ∈ u.memo, k ∈ w.memo ∨ k.Sublist xs ∧ k.length ≤ depth
  size : u.expanded + w.memo.size = w.expanded + u.memo.size
  work : calls u + width * w.expanded ≤ calls w + budget + width * u.expanded

variable {width depth i j : Nat} {xs ys : List Var} {w u t : Work}

private theorem Bounds.trans (h : Bounds width xs depth i w u)
    (g : Bounds width xs depth j u t) : Bounds width xs depth (i+j) w t := by
  refine ⟨fun k hk => g.keep k (h.keep k hk),?_,?_,?_⟩
  · intro k hk
    exact (g.keys k hk).elim (h.keys k) Or.inr
  · have := h.size
    have := g.size
    omega
  · have := h.work
    have := g.work
    omega

private theorem Bounds.weaken (h : Bounds width ys depth i w u)
    (sub : ys.Sublist xs) : Bounds width xs depth i w u := by
  refine ⟨h.keep,?_,h.size,h.work⟩
  intro k hk
  exact (h.keys k hk).imp_right fun g => ⟨g.1.trans sub,g.2⟩

private theorem loop_bounds (visit : Var → Choice → Work → Choice × Work) (lower : Nat)
    (vs : List Var) (best : Choice) (w : Work)
    (child : ∀ v ∈ vs, ∀ c cache, Bounds width xs depth 1 cache (visit v c cache).2) :
    Bounds width xs depth vs.length w (loop visit lower vs best w).2 := by
  induction vs generalizing best w with
  | nil =>
    rw [loop]
    exact ⟨fun _ h => h, fun _ h => .inl h,rfl,Nat.le_refl _⟩
  | cons v vs ih =>
    rw [loop]
    split
    · refine ⟨fun _ h => h,fun _ h => .inl h,rfl,?_⟩
      simp only [calls,List.length_cons]
      omega
    · rw [List.length_cons,Nat.add_comm]
      exact (child v List.mem_cons_self best w).trans
        (ih _ _ fun x hx => child x (List.mem_cons_of_mem v hx))

private theorem hit (width : Nat) (xs : List Var) (depth : Nat) (w : Work) :
    Bounds width xs depth 1 w {w with hits := w.hits + 1} := by
  refine ⟨fun _ h => h,fun _ h => .inl h,rfl,?_⟩
  simp only [calls]
  omega

private theorem fresh (miss : w.memo[xs]? = none) : xs ∉ w.memo := by
  simp [Std.HashMap.mem_iff_isSome_getElem?,miss]

/-- Descendants can only have shorter keys. Thus no recursive miss on
this key can occur before its insertion, and it will stay cached. -/
private theorem store (c : Choice) (h : Bounds width xs depth xs.length w u)
    (miss : w.memo[xs]? = none) (len : xs.length = depth + 1) (le : xs.length ≤ width) :
    Bounds width xs (depth+1) 1 w (save u xs c) := by
  have absent : xs ∉ u.memo := by
    intro mem
    have lt := ((h.keys xs mem).resolve_left (fresh miss)).2
    omega
  refine ⟨fun k hk => Std.HashMap.mem_insert.mpr (.inr (h.keep k hk)),?_,?_,?_⟩
  · intro k hk
    rcases Std.HashMap.mem_insert.mp hk with same | prev
    · obtain rfl := beq_iff_eq.mp same
      exact .inr ⟨.refl _,Nat.le_of_eq len⟩
    · exact (h.keys k prev).imp_right fun g => ⟨g.1,Nat.le_succ_of_le g.2⟩
  · simp only [save,Std.HashMap.size_insert,if_neg absent]
    have eq := h.size
    omega
  · have lt := h.work
    simp only [save,calls,Nat.mul_succ] at *
    omega

private theorem run_bounds (n : Nat) (ds : List BDD) (xs : List Var) (w : Work)
    (len : xs.length = n) (le : n ≤ width) :
    Bounds width xs n 1 w (run n ds xs w).2 := by
  induction n generalizing ds xs w with
  | zero =>
    rw [run]
    split
    · exact hit ..
    · rename_i miss
      refine ⟨fun _ hk => Std.HashMap.mem_insert.mpr (.inr hk),?_,?_,?_⟩
      · intro k hk
        rcases Std.HashMap.mem_insert.mp hk with same | prev
        · obtain rfl := beq_iff_eq.mp same
          exact .inr ⟨.refl _,Nat.le_of_eq len⟩
        · exact .inl prev
      · simp only [save,Std.HashMap.size_insert,if_neg (fresh miss)]
        omega
      · simp only [calls,save,Nat.mul_succ]
        omega
  | succ n ih =>
    rw [run]
    split
    · exact hit ..
    · rename_i miss
      apply store _ _ miss len (by omega)
      apply loop_bounds
      intro v hv best cache
      dsimp only
      split
      · refine ⟨fun _ h => h,fun _ h => .inl h,rfl,?_⟩
        simp only [calls]
        omega
      · have erased : (xs.erase v).length = n := by rw [List.length_erase_of_mem hv,len]; rfl
        exact (ih _ _ cache erased (Nat.le_of_succ_le le)).weaken List.erase_sublist

/-- There are at most 2^n cache misses. The root and up to n edges
per miss cover all lookups, even counting the pruned choices. -/
theorem complexity (ds : List BDD) (xs : List Var) :
    let w := (run xs.length ds xs {}).2
    (∀ ys ∈ w.memo, ys.Sublist xs) ∧ w.expanded = w.memo.size ∧
      w.expanded ≤ 2 ^ xs.length ∧
      w.expanded + w.hits + w.pruned ≤ 1 + xs.length * w.expanded := by
  intro w
  have h := run_bounds xs.length ds xs {} rfl (Nat.le_refl _)
  have sub : ∀ ys ∈ w.memo, ys.Sublist xs := by
    intro ys hy
    exact ((h.keys ys hy).resolve_left (by simp)).1
  have eq : w.expanded = w.memo.size := by simpa using h.size
  refine ⟨sub,eq,eq ▸ ?_,?_⟩
  · exact size_bound xs w.memo sub
  · simpa [calls] using h.work

theorem solve_bound (ds : List BDD) (xs : List Var) :
    let r := solve ds xs
    r.expanded ≤ 2 ^ xs.length ∧
      r.expanded + r.hits + r.pruned ≤ 1 + xs.length * r.expanded :=
  (complexity ds xs).2.2

#print axioms complexity
#print axioms solve_bound
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.DP
