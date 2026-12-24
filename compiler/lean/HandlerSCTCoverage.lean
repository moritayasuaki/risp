import HandlerSCTUnion

/-!
Coverage of a product by a union of products. Split on one slot,
then visit each distinct set of compatible branches just once.
Each branch caches when its suffix covers the entire query suffix.
-/
namespace Risp.HandlerGroup.SizeChange.Symbolic

/-- Number of leading slots to discard before the remaining target
contains the remaining query. A mismatch of arities never reaches
zero while both lists still have slots. -/
private def skip : Domains → Domains → Nat
  | [], [] => 0
  | q :: qs, d :: ds =>
    let k := skip qs ds
    if k == 0 && wider d q then 0 else k+1
  | _, _ => 1

private abbrev Branch := Domains × Nat

private def prepare (qs : Domains) (targets : List Domains) : List Branch :=
  targets.map fun ds => (ds, skip qs ds)

private def matchesAt (a : Arc) : Branch → Bool
  | ([], _) => false
  | (d :: _, _) => decide (a ∈ d)

private def restrictTo (mask : List Bool) (bs : List Branch) : List Branch :=
  (mask.zip bs).filterMap fun (take,b) =>
    if take then some (b.1.tail, b.2 - 1) else none

/-- Sharing masks avoids comparing entire residual products for
equality. Compatible values induce exactly the same recursive call. -/
private def visit : Domains → List Branch → Bool
  | [], bs => bs.any fun b => b.2 == 0
  | q :: qs, bs =>
    (bs.any fun b => b.2 == 0) || (!bs.isEmpty &&
      (q.map fun a => bs.map (matchesAt a)).eraseDups.all
        (fun mask => visit qs (restrictTo mask bs)))

private def targets (c : Cube) (cs : List Cube) : List Domains :=
  (cs.filter (fun d => d.src == c.src && d.dst == c.dst)).map Cube.slots

def contained (c : Cube) (cs : List Cube) : Bool :=
  c.slots.any List.isEmpty || visit c.slots (prepare c.slots (targets c cs))


private theorem skip_zero (qs ds : Domains) :
    skip qs ds = 0 ↔ contains ds qs = true := by
  induction qs generalizing ds with
  | nil => cases ds <;> simp [skip,contains]
  | cons q qs ih =>
    cases ds with
    | nil => simp [skip,contains]
    | cons d ds =>
      cases h : wider d q <;> simp [skip,contains,h,← ih]

private theorem skip_step (q d : List Arc) (qs ds : Domains) :
    skip (q::qs) (d::ds) - 1 = skip qs ds := by
  simp only [skip]
  split
  · rename_i ok
    exact (beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).1).symm
  · rfl

private def cofactor (a : Arc) (ts : List Domains) : List Domains :=
  ts.filterMap fun t => match t with
    | [] => none
    | d::ds => if a ∈ d then some ds else none

private theorem restrict_eq (q : List Arc) (qs : Domains) (ts : List Domains) (a : Arc) :
    let bs := prepare (q::qs) ts
    restrictTo (bs.map (matchesAt a)) bs = prepare qs (cofactor a ts) := by
  simp only [restrictTo,prepare,cofactor]
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | nil => simpa [matchesAt] using ih
    | cons d ds =>
      by_cases h : a ∈ d <;> simp [matchesAt,h,skip_step,ih,-List.map_map]

private def Accepts (ts : List Domains) (xs : List Arc) :=
  ∃ t ∈ ts, Represents t xs

private theorem cofactor_iff (a : Arc) (xs : List Arc) (ts : List Domains) :
    Accepts (cofactor a ts) xs ↔ Accepts ts (a::xs) := by
  induction ts with
  | nil => simp [cofactor,Accepts]
  | cons t ts ih =>
    cases t with
    | nil => simpa [Accepts,cofactor,Represents] using ih
    | cons d ds =>
      by_cases h : a ∈ d <;> simp [Accepts,cofactor,Represents,h] at ih ⊢ <;> rw [ih]

private theorem empty_iff (qs : Domains) :
    qs.any List.isEmpty = false ↔ ∃ xs, Represents qs xs := by
  induction qs with
  | nil => exact ⟨fun _ => ⟨[],trivial⟩,fun _ => rfl⟩
  | cons q qs ih =>
    rw [List.any_cons, Bool.or_eq_false_iff, ih]
    constructor
    · rintro ⟨h,xs,hx⟩
      cases q with
      | nil => contradiction
      | cons a as => exact ⟨a::xs,List.mem_cons_self,hx⟩
    · rintro ⟨_ | ⟨a,xs⟩,r⟩
      · contradiction
      refine ⟨?_,xs,r.2⟩
      cases q with
      | nil => exact absurd r.1 List.not_mem_nil
      | cons => rfl


private theorem covers_iff (qs : Domains) (ts : List Domains)
    (inh : ∃ xs, Represents qs xs) :
    visit qs (prepare qs ts) = true ↔ ∀ xs, Represents qs xs → Accepts ts xs := by
  have hit (rs : Domains) (us : List Domains) :
      ((prepare rs us).any fun b => b.2 == 0) = true ↔ ∃ u ∈ us, contains u rs = true := by
    simp [prepare,List.any_eq_true,skip_zero]
  induction qs generalizing ts with
  | nil =>
    rw [visit, hit]
    constructor
    · rintro ⟨u,hu,inc⟩ xs h
      exact ⟨u,hu,widen inc h⟩
    · intro covered
      obtain ⟨_ | ⟨d,ds⟩,hu,rep⟩ := covered [] trivial
      · exact ⟨[],hu,rfl⟩
      · contradiction
  | cons q qs ih =>
    obtain ⟨_ | ⟨x,xs⟩,r⟩ := inh
    · contradiction
    have tailInh : ∃ xs, Represents qs xs := ⟨xs,r.2⟩
    rw [visit,Bool.or_eq_true,hit,Bool.and_eq_true,List.all_eq_true]
    constructor
    · rintro (⟨u,hu,inc⟩ | ⟨_,all⟩) ys p
      · exact ⟨u,hu,widen inc p⟩
      cases ys with
      | nil => contradiction
      | cons a as =>
        have ok := all _ (List.mem_eraseDups.mpr (List.mem_map.mpr ⟨a,p.1,rfl⟩))
        rw [restrict_eq] at ok
        exact (cofactor_iff _ _ _).mp ((ih _ tailInh).mp ok as p.2)
    · intro all
      right
      refine ⟨?_,?_⟩
      · obtain ⟨u,hu,_⟩ := all _ r
        cases ts with
        | nil => contradiction
        | cons => rfl
      · intro mask hm
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp hm)
        rw [restrict_eq]
        apply (ih _ tailInh).mpr
        intro ys p
        exact (cofactor_iff _ _ _).mpr (all (a::ys) ⟨ha,p⟩)

private theorem targets_iff (c : Cube) (cs : List Cube) (xs : List Arc) :
    Accepts (targets c cs) xs ↔ Member cs ⟨c.src,c.dst,xs⟩ := by
  simp [Accepts,targets,Member,Holds,and_assoc]
  constructor
  · rintro ⟨_,⟨u,hu,src,dst,rfl⟩,slots⟩
    exact ⟨u,hu,src,dst,slots⟩
  · rintro ⟨u,hu,src,dst,slots⟩
    exact ⟨_,⟨u,hu,src,dst,rfl⟩,slots⟩

theorem contained_iff (c : Cube) (cs : List Cube) :
    contained c cs = true ↔ ∀ g, Holds c g → Member cs g := by
  rw [contained,Bool.or_eq_true]
  constructor
  · rintro (empty | ok) g hg
    · have nonempty := (empty_iff c.slots).mpr ⟨_,hg.2.2⟩
      rw [empty] at nonempty
      contradiction
    have hit := (covers_iff _ _ ⟨_,hg.2.2⟩).mp ok _ hg.2.2
    have same : g = ⟨c.src,c.dst,g.arcs⟩ := by rw [hg.1,hg.2.1]
    exact same.symm ▸ (targets_iff c cs g.arcs).mp hit
  · intro all
    cases empty : c.slots.any List.isEmpty with
    | true => exact .inl rfl
    | false =>
      right
      refine (covers_iff _ _ ((empty_iff _).mp empty)).mpr ?_
      intro xs h
      exact (targets_iff c cs xs).mpr (all _ ⟨rfl,rfl,h⟩)

#print axioms contained_iff
end Risp.HandlerGroup.SizeChange.Symbolic
