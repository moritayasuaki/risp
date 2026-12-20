import HandlerSCTIndependent

/-!
Find the component of the first test in the graph joining tests that
occur in a common root. Cache each support once. A pass adds all tests
of every root touched by the current component. A strict increase can
happen at most as many times as there are live tests.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Independent

structure Parts where
  left : List BDD
  right : List BDD
  pick : Var → Bool

private abbrev Mask := Std.HashSet Var
private abbrev Index := List (BDD × List Var)

private def index (ds : List BDD) : Index := ds.map fun d => (d,support [d])

private def additions (roots : Index) (seen : Mask) : List Var :=
  roots.flatMap fun r => if r.2.any seen.contains then r.2 else []

private def expand (roots : Index) (seen : Mask) : Mask :=
  seen.insertMany (additions roots seen)

private def close (roots : Index) : Nat → Mask → Mask
  | 0, seen => seen
  | fuel+1, seen =>
    let next := expand roots seen
    if next.size ≤ seen.size then seen else close roots fuel next

def partition (ds : List BDD) (xs : List Var) : Parts :=
  let roots := index ds
  let seen := close roots xs.length (.ofList xs.head?.toList)
  let sides := roots.partition fun r => r.2.any seen.contains
  ⟨sides.1.map Prod.fst,sides.2.map Prod.fst,seen.contains⟩

private theorem mem_expand {v : Var} {roots : Index} {seen : Mask} :
    v ∈ expand roots seen ↔ v ∈ seen ∨
      ∃ r ∈ roots, r.2.any seen.contains = true ∧ v ∈ r.2 := by
  simp only [expand,additions,Std.HashSet.mem_insertMany_list,List.contains_iff_mem,List.mem_flatMap,
    List.mem_ite_nil_right]

private theorem distinct (seen : Mask) : seen.toList.Nodup :=
  Std.HashSet.distinct_toList.imp fun h eq => Bool.eq_false_iff.mp h (beq_iff_eq.mpr eq)

private theorem seed_sub (xs : List Var) :
    (Std.HashSet.ofList xs.head?.toList).toList ⊆ xs := by
  intro v hv
  simp only [Std.HashSet.mem_toList,Std.HashSet.mem_ofList,List.contains_iff_mem] at hv
  cases xs <;> simp_all

private theorem expand_sub {roots : Index} {xs : List Var} {seen : Mask}
    (live : ∀ r ∈ roots, r.2 ⊆ xs) (sub : seen.toList ⊆ xs) :
    (expand roots seen).toList ⊆ xs := by
  intro v hv
  rcases mem_expand.mp (Std.HashSet.mem_toList.mp hv) with h | ⟨r,hr,_,h⟩
  · exact sub (Std.HashSet.mem_toList.mpr h)
  · exact live r hr h

private theorem stable {roots : Index} {xs : List Var}
    (live : ∀ r ∈ roots, r.2 ⊆ xs) (fuel : Nat) (seen : Mask)
    (sub : seen.toList ⊆ xs) (budget : xs.length ≤ fuel + seen.size) :
    let done := close roots fuel seen
    ∀ r ∈ roots, r.2.any done.contains = true → ∀ v ∈ r.2, v ∈ done := by
  induction fuel generalizing seen with
  | zero =>
    dsimp only [close]
    intro r hr _ v hv
    apply Classical.byContradiction
    intro miss
    have nd := List.nodup_cons.mpr ⟨mt Std.HashSet.mem_toList.mp miss,distinct seen⟩
    have bound := size_le nd (List.cons_subset.mpr ⟨live r hr hv,sub⟩)
    rw [List.length_cons,Std.HashSet.length_toList] at bound
    omega
  | succ fuel ih =>
    rw [close]
    dsimp only
    split
    · rename_i stop
      intro r hr touch v hv
      apply Classical.byContradiction
      intro miss
      have nd := List.nodup_cons.mpr ⟨mt Std.HashSet.mem_toList.mp miss,distinct seen⟩
      have more : v :: seen.toList ⊆ (expand roots seen).toList := by
        rw [List.cons_subset]
        exact ⟨Std.HashSet.mem_toList.mpr (mem_expand.mpr (.inr ⟨r,hr,touch,hv⟩)),
          fun _ h => Std.HashSet.mem_toList.mpr (mem_expand.mpr (.inl (Std.HashSet.mem_toList.mp h)))⟩
      have bound := size_le nd more
      rw [List.length_cons,Std.HashSet.length_toList,Std.HashSet.length_toList] at bound
      omega
    · exact ih _ (expand_sub live sub) (by omega)

private theorem singleton_support {d : BDD} (red : Reduced d) (v : Var) :
    v ∈ support [d] ↔ Depends d v := by
  simpa using support_iff (ds := [d]) (by simpa using red) v

private theorem index_live {ds : List BDD} {xs : List Var} (h : Live ds xs) :
    ∀ r ∈ index ds, r.2 ⊆ xs := by
  intro r hr v hv
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hr
  exact (h.support v).mpr ⟨d,hd,(singleton_support (h.red d hd) v).mp hv⟩

theorem partition_ok {ds : List BDD} {xs : List Var} (h : Live ds xs) :
    let b := partition ds xs
    Split ds b.left b.right b.pick := by
  have done := stable (index_live h) xs.length _ (seed_sub xs) (by omega)
  simp only [partition,index,List.partition_eq_filter_filter,List.filter_map,List.map_map,
    Function.comp_def,List.map_id']
  refine ⟨h.nd,h.nd.filter _,h.nd.filter _,?_,?_,?_,?_,?_⟩
  · intro d
    simp only [List.mem_filter,Bool.not_eq_true']
    rw [← and_or_left]
    rw [← Bool.not_eq_true]
    exact ⟨fun hd => ⟨hd,Classical.em _⟩,And.left⟩
  · exact fun d hd => h.red d (List.mem_filter.mp hd).1
  · exact fun d hd => h.red d (List.mem_filter.mp hd).1
  · intro d hd v dep
    obtain ⟨mem,touch⟩ := List.mem_filter.mp hd
    exact Std.HashSet.contains_iff_mem.mpr (done (d,support [d])
      (List.mem_map.mpr ⟨d,mem,rfl⟩) touch v ((singleton_support (h.red d mem) v).mpr dep))
  · intro d hd v dep
    obtain ⟨mem,miss⟩ := List.mem_filter.mp hd
    apply Bool.eq_false_iff.mpr
    intro hit
    rw [Bool.not_eq_true',← Bool.not_eq_true] at miss
    exact miss (List.any_eq_true.mpr ⟨v,(singleton_support (h.red d mem) v).mpr dep,hit⟩)

private theorem invariant {roots : Index} {p : Var → Prop}
    (closed : ∀ r ∈ roots, ∀ u ∈ r.2, ∀ v ∈ r.2, p u → p v)
    (fuel : Nat) (seen : Mask) (sub : ∀ v ∈ seen, p v) :
    ∀ v ∈ close roots fuel seen, p v := by
  induction fuel generalizing seen with
  | zero => exact sub
  | succ fuel ih =>
    rw [close]
    split
    · exact sub
    · apply ih
      intro v hv
      rcases mem_expand.mp hv with h | ⟨r,hr,any,mem⟩
      · exact sub v h
      · obtain ⟨u,hu,hit⟩ := List.any_eq_true.mp any
        exact closed r hr u hu v mem (sub u (Std.HashSet.contains_iff_mem.mp hit))

/-- The selected tests form the smallest set containing the seed and
closed under dependencies of a common root. -/
theorem partition_component {ds : List BDD} {x : Var} {xs : List Var}
    (h : Live ds (x :: xs)) :
    let pick := (partition ds (x :: xs)).pick
    pick x = true ∧ ∀ p : Var → Prop, p x →
      (∀ d ∈ ds, ∀ u v, Depends d u → Depends d v → p u → p v) →
      ∀ v, pick v = true → p v := by
  constructor
  · have keep (fuel : Nat) (seen : Mask) (hit : x ∈ seen) :
        x ∈ close (index ds) fuel seen := by
      induction fuel generalizing seen with
      | zero => exact hit
      | succ fuel ih =>
        rw [close]
        split
        · exact hit
        · exact ih _ (mem_expand.mpr (.inl hit))
    exact Std.HashSet.contains_iff_mem.mpr (keep _ _ (by simp))
  · intro p seed closed v hit
    refine invariant (roots := index ds) (p := p) ?_ _ _ ?_ v (Std.HashSet.contains_iff_mem.mp hit)
    · intro r hr u hu w hw
      obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hr
      exact closed d hd u w ((singleton_support (h.red d hd) u).mp hu)
        ((singleton_support (h.red d hd) w).mp hw)
    · simpa [Std.HashSet.mem_ofList] using seed

theorem count_mono {as ds : List BDD} (sub : as ⊆ ds) : count as ≤ count ds := by
  rw [← nodes_length,← nodes_length ds]
  apply size_le (nodes_nodup as)
  intro z hz
  obtain ⟨d,hd,hz⟩ := mem_nodes.mp hz
  exact mem_nodes.mpr ⟨d,sub hd,hz⟩

private def cached (roots : Index) := (roots.map (fun r => r.2.length)).sum

private theorem cached_le {ds : List BDD} {xs : List Var} (h : Live ds xs) :
    cached (index ds) ≤ ds.length * xs.length := by
  have bound (roots : Index) (sub : roots ⊆ index ds) : cached roots ≤ roots.length * xs.length := by
    induction roots with
    | nil => simp [cached]
    | cons r rs ih =>
      obtain ⟨hr,rest⟩ := List.cons_subset.mp sub
      have nd : r.2.Nodup := by
        obtain ⟨d,_,rfl⟩ := List.mem_map.mp hr
        exact support_nodup [d]
      have le := size_le nd (index_live h r hr)
      have tail := ih rest
      simp only [cached,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at tail ⊢
      omega
  simpa only [index,List.length_map] using bound (index ds) (fun _ hit => hit)

private theorem additions_le (roots : Index) (seen : Mask) :
    (additions roots seen).length ≤ cached roots := by
  induction roots with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    simp only [additions,List.flatMap_cons,List.length_append,cached,List.map_cons,List.sum_cons]
    exact Nat.add_le_add (by split <;> simp) ih

/-- Mirror the passes of `close`, charging every mask and the entire
concatenation of touched supports even when the pass finds no change. -/
private def passes (roots : Index) : Nat → Mask → Nat
  | 0, seen => seen.size
  | fuel+1, seen =>
    let next := expand roots seen
    seen.size + (additions roots seen).length +
      (if next.size ≤ seen.size then next.size else passes roots fuel next)

private theorem passes_le {roots : Index} {xs : List Var}
    (live : ∀ r ∈ roots, r.2 ⊆ xs) (fuel : Nat) (seen : Mask) (sub : seen.toList ⊆ xs) :
    passes roots fuel seen ≤ fuel * (cached roots + xs.length) + xs.length := by
  induction fuel generalizing seen with
  | zero =>
    simpa [passes,Std.HashSet.length_toList] using size_le (distinct seen) sub
  | succ fuel ih =>
    have width := size_le (distinct seen) sub
    rw [Std.HashSet.length_toList] at width
    have adds := additions_le roots seen
    rw [passes,Nat.succ_mul]
    split
    · omega
    · have tail := ih _ (expand_sub live sub)
      omega

/-- Variable references in the support index and every expansion.
This deliberately counts the sum over passes, bounding peak storage
even without reclaiming old masks. Root references are separate. -/
def partitionEntries (ds : List BDD) (xs : List Var) :=
  cached (index ds) + passes (index ds) xs.length (.ofList xs.head?.toList)

theorem partition_space {ds : List BDD} {xs : List Var} (h : Live ds xs) :
    let n := xs.length
    let r := ds.length
    partitionEntries ds xs ≤ r*n + n*(r*n+n) + n := by
  dsimp only [partitionEntries]
  rw [Nat.add_assoc (ds.length * xs.length)]
  exact Nat.add_le_add (cached_le h)
    (Nat.le_trans (passes_le (index_live h) xs.length _ (seed_sub xs))
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.add_le_add_right (cached_le h) _)) _))

#print axioms partition_ok
#print axioms partition_component
#print axioms count_mono
#print axioms partition_space
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Independent
