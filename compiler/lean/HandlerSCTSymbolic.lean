import HandlerSCTAntichain
import HandlerSCTSymbolicTest
import HandlerSCTUnion
import HandlerSCTSymbolicSub

/-!
Symbolic path closure. Prepending one concrete edge maps each output
choice independently. Appending it instead could copy a single choice
to two slots and lose the correlation between them.
-/
namespace Risp.HandlerGroup.SizeChange.Symbolic

variable {base : List Graph} {cs ds es : List Cube} {a b g : Graph} {c : Cube}

def point (g : Graph) : Cube :=
  ⟨g.src,g.dst,g.arcs.map (fun x => [x])⟩

private theorem point_iff : Holds (point a) g ↔ a = g := by
  have aux (xs ys : List Arc) : Represents (xs.map (fun x => [x])) ys ↔ xs = ys := by
    induction xs generalizing ys with
    | nil => cases ys <;> simp [Represents]
    | cons x xs ih =>
      cases ys with
      | nil => simp [Represents]
      | cons y ys => simp only [List.map_cons,Represents,List.mem_singleton,ih,
          List.cons.injEq,eq_comm (a := y)]
  cases a; cases g
  simp [Holds,point,aux]

theorem point_contained (cs : List Cube) (g : Graph) :
    contained (point g) cs = true ↔ Member cs g := by
  rw [contained_iff]
  simp [point_iff]

instance (cs : List Cube) (g : Graph) : Decidable (Member cs g) :=
  decidable_of_iff _ (point_contained cs g)

def prepend (a : Graph) (c : Cube) : Cube :=
  ⟨a.src,c.dst,c.slots.map fun choices => (choices.map (follow a.arcs)).eraseDups⟩

private theorem map_iff (f : Arc → Arc) (slots : Domains) (xs : List Arc) :
    Represents (slots.map fun d => (d.map f).eraseDups) xs ↔
      ∃ ys, Represents slots ys ∧ ys.map f = xs := by
  induction slots generalizing xs with
  | nil =>
    cases xs <;> constructor
    · intro; exact ⟨[],trivial,rfl⟩
    · intro; trivial
    · intro h; contradiction
    · rintro ⟨_|_,h,eq⟩ <;> contradiction
  | cons d ds ih =>
    cases xs with
    | nil =>
      constructor
      · intro h; contradiction
      · rintro ⟨_|_,h,eq⟩ <;> contradiction
    | cons x xs =>
      simp only [List.map_cons,Represents,List.mem_eraseDups,List.mem_map,ih]
      constructor
      · rintro ⟨⟨y,hy,rfl⟩,ys,rep,rfl⟩
        exact ⟨y::ys,⟨hy,rep⟩,rfl⟩
      · rintro ⟨_|⟨y,ys⟩,rep,eq⟩
        · contradiction
        cases eq
        exact ⟨⟨y,rep.1,rfl⟩,ys,rep.2,rfl⟩

theorem prepend_iff (a : Graph) (c : Cube) (g : Graph) :
    Holds (prepend a c) g ↔ ∃ b, Holds c b ∧ compose a b = g := by
  simp only [Holds,prepend,map_iff]
  constructor
  · rintro ⟨src,dst,ys,rep,eq⟩
    exact ⟨⟨c.src,c.dst,ys⟩,⟨rfl,rfl,rep⟩,by simp [compose,src,dst,eq]⟩
  · rintro ⟨b,⟨_,dst,rep⟩,rfl⟩
    exact ⟨rfl,dst,b.arcs,rep,rfl⟩

def products (a : Graph) (cs : List Cube) : List Cube :=
  cs.filterMap fun c => if a.dst = c.src then some (prepend a c) else none

theorem products_iff : Member (products a cs) g ↔
    ∃ b, Member cs b ∧ a.dst = b.src ∧ compose a b = g := by
  constructor
  · rintro ⟨c,hc,hit⟩
    obtain ⟨d,hd,eq⟩ := List.mem_filterMap.mp hc
    obtain ⟨ends,hitEq⟩ := Option.ite_none_right_eq_some.mp eq
    cases hitEq
    obtain ⟨b,hb,rfl⟩ := (prepend_iff _ _ _).mp hit
    exact ⟨b,⟨d,hd,hb⟩,ends.trans hb.1,rfl⟩
  · rintro ⟨b,⟨d,hd,hb⟩,ends,rfl⟩
    exact ⟨prepend a d, List.mem_filterMap.mpr ⟨d,hd,if_pos (ends.trans hb.1.symm)⟩,
      (prepend_iff _ _ _).mpr ⟨b,hb,rfl⟩⟩

def check (c : Cube) : Bool := if c.src = c.dst then safe c.slots else true

theorem check_iff (cs : List Cube) :
    cs.all check = true ↔ ∀ g, Member cs g → passes g = true := by
  rw [List.all_eq_true]
  constructor
  · rintro ok g ⟨c,hc,src,dst,rep⟩
    have h := ok c hc
    rw [← Frontier.check_eq,Frontier.check]
    unfold check at h
    rw [src,dst] at h
    split
    · rename_i loop
      rw [if_pos loop] at h
      simpa using (safe_iff _).mp h _ rep
    · rfl
  · intro ok c hc
    unfold check
    split
    · rename_i loop
      apply (safe_iff _).mpr
      intro xs rep
      have pass := ok ⟨c.src,c.dst,xs⟩ ⟨c,hc,rfl,rfl,rep⟩
      simpa [← Frontier.check_eq,Frontier.check,loop] using pass
    · rfl

/-- The live diagram can represent weaker bounds. Inclusion always
points from a concrete path to a retained, no-stronger path. -/
private def Refines (cs ds : List Cube) := ∀ g, Member cs g → Dominated ds g
private def Valid (base : List Graph) (cs : List Cube) :=
  ∀ g, Member cs g → g ∈ saturate base

private theorem Dominated.relax (h : Dominated cs a) (ab : Sub a b) : Dominated cs b := by
  obtain ⟨p,hp,pa⟩ := h
  exact ⟨p,hp,pa.trans ab⟩

private theorem Refines.lift (h : Refines cs ds) (hg : Dominated cs g) : Dominated ds g := by
  obtain ⟨a,ha,ag⟩ := hg
  exact (h a ha).relax ag

private theorem Refines.trans (h : Refines cs ds) (k : Refines ds es) : Refines cs es :=
  fun _ hg => k.lift (h _ hg)

private theorem Refines.refl (cs) : Refines cs cs := fun g hg => ⟨g,hg,Sub.refl _⟩

private theorem member_append : Member (cs ++ ds) g ↔ Member cs g ∨ Member ds g := by
  simp only [Member,List.mem_append,or_and_right,exists_or]

/-- Drop incoming paths already covered, then evict old paths
covered by the survivors. Factoring the exact union cannot add
spurious combinations of argument origins. -/
private def merge (cs extra : List Cube) : List Cube :=
  let fresh := extra.filter fun c => !(covered c cs)
  if fresh.isEmpty then cs
  else insertAll (cs.filter fun c => !(covered c fresh)) fresh

private theorem merge_spec (cs extra : List Cube) :
    Refines (cs ++ extra) (merge cs extra) ∧
      ∀ g, Member (merge cs extra) g → Member (cs ++ extra) g := by
  let fresh := extra.filter fun c => !(covered c cs)
  have old : Refines cs (merge cs extra) := by
    simp only [merge]
    split
    · exact .refl _
    · rintro g ⟨c,hc,hg⟩
      by_cases ok : covered c fresh = true
      · obtain ⟨q,hq,le⟩ := (covered_iff _ _).mp ok _ hg
        exact ⟨q,insertAll_iff.mpr (member_append.mpr (.inr hq)),le⟩
      · exact ⟨g, insertAll_iff.mpr (member_append.mpr
          (.inl ⟨c,List.mem_filter.mpr ⟨hc,by simpa using ok⟩,hg⟩)),Sub.refl _⟩
  constructor
  · intro g hg
    rcases member_append.mp hg with prev | ⟨c,hc,hit⟩
    · exact old _ prev
    by_cases ok : covered c cs = true
    · exact old.lift ((covered_iff _ _).mp ok _ hit)
    · have mem : c ∈ fresh := List.mem_filter.mpr ⟨hc,by simpa using ok⟩
      change Dominated (if fresh.isEmpty then cs else insertAll _ fresh) g
      rw [if_neg (fun empty => List.not_mem_nil (List.isEmpty_iff.mp empty ▸ mem))]
      exact ⟨g,insertAll_iff.mpr (member_append.mpr (.inr ⟨c,mem,hit⟩)),Sub.refl _⟩
  · simp only [merge]
    split
    · exact fun _ h => member_append.mpr (.inl h)
    intro g hg
    obtain ⟨c,mem,hit⟩ := insertAll_iff.mp hg
    exact ⟨c,List.mem_append.mpr ((List.mem_append.mp mem).imp
      (fun h => (List.mem_filter.mp h).1) (fun h => (List.mem_filter.mp h).1)),hit⟩

/-- Introduce the generator alongside its images. The next generator
can already see the factored result in the very first sweep. -/
private def extend (a : Graph) (cs : List Cube) := products a cs ++ [point a]

private theorem extend_iff : Member (extend a cs) g ↔ Member (products a cs) g ∨ a = g := by
  rw [extend,member_append]
  simp [Member,point_iff]

private def sweep (cs : List Cube) : List Graph → List Cube
  | [] => cs
  | edge :: more => sweep (merge cs (extend edge cs)) more

private theorem sweep_spec (edges : List Graph) (sub : edges ⊆ saturate base) (ok : Valid base cs) :
    Valid base (sweep cs edges) ∧ Refines cs (sweep cs edges) ∧
    ∀ a ∈ edges, Refines (extend a cs) (sweep cs edges) := by
  induction edges generalizing cs with
  | nil => exact ⟨ok,.refl _,by simp⟩
  | cons a rest ih =>
    let next := merge cs (extend a cs)
    have spec := merge_spec cs (extend a cs)
    have prior : Refines cs next := fun _ h => spec.1 _ (member_append.mpr (.inl h))
    have paths : Valid base next := by
      intro g hg
      rcases member_append.mp (spec.2 g hg) with old | added
      · exact ok g old
      rcases extend_iff.mp added with prod | rfl
      · obtain ⟨b,hb,ends,rfl⟩ := products_iff.mp prod
        exact saturate_closed base (sub List.mem_cons_self) (ok _ hb) ends
      · exact sub List.mem_cons_self
    obtain ⟨valid,previous,done⟩ := ih (fun _ h => sub (.tail _ h)) paths
    refine ⟨valid,prior.trans previous,?_⟩
    intro b hb g hg
    rcases List.mem_cons.mp hb with rfl | later
    · exact previous.lift (spec.1 g (member_append.mpr (.inr hg)))
    rcases extend_iff.mp hg with prod | rfl
    case inr => exact done _ later _ (extend_iff.mpr (.inr rfl))
    obtain ⟨d,hd,ends,rfl⟩ := products_iff.mp prod
    obtain ⟨p,hp,pd⟩ := prior d hd
    have hit : Member (products b next) (compose b p) :=
      products_iff.mpr ⟨p,hp,ends.trans pd.src.symm,rfl⟩
    exact (done b later _ (extend_iff.mpr (.inl hit))).relax ((Sub.refl b).compose pd)

private def seed (base : List Graph) := (reduce [] base).reverse

private theorem seed_valid (base : List Graph) : seed base ⊆ saturate base := by
  intro a ha
  have sub : reduce [] base ⊆ base := by simpa using reduce_subset [] base
  exact mem_saturate (sub (List.mem_reverse.mp ha))

private theorem seed_cover (base : List Graph) : Covers (seed base) base := by
  intro a ha
  obtain ⟨g,hg,le⟩ := reduce_covers [] base a (List.mem_append_right _ ha)
  exact ⟨g,List.mem_reverse.mpr hg,le⟩

/-- When a callback has a single outgoing edge back to its caller,
two trips can independently update a flag while restoring the order of
two swapped arguments. Precompute both rotations. This schedules at most
two extra paths per generator without taking a cross product. -/
private def shortcuts (edges : List Graph) : List Graph :=
  let idx := bySource id edges
  edges.flatMap fun a =>
    if a.src = a.dst then [] else
    match idx.getD a.dst [] with
    | [b] => if b.dst = a.src then
        [compose a b,compose b a].map (fun g => compose g g)
      else []
    | _ => []

private theorem shortcuts_valid (sub : edges ⊆ saturate base) :
    shortcuts edges ⊆ saturate base := by
  intro g hg
  obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp hg
  simp only [bySource_eq,List.map_id] at mem
  split at mem
  · contradiction
  split at mem
  · rename_i b only
    have hit : b ∈ edges.filter (fun h => h.src == a.dst) := only.symm ▸ List.mem_cons_self
    obtain ⟨hb,eq⟩ := List.mem_filter.mp hit
    have ab := (beq_iff_eq.mp eq).symm
    split at mem
    · rename_i ba
      obtain ⟨h,hh,rfl⟩ := List.mem_map.mp mem
      rcases List.mem_cons.mp hh with rfl | hh
      · have path := saturate_closed base (sub ha) (sub hb) ab
        exact saturate_closed base path path ba
      · obtain rfl := List.mem_singleton.mp hh
        have path := saturate_closed base (sub hb) (sub ha) ba
        exact saturate_closed base path path ab
    · contradiction
  · contradiction

private def done (next cs : List Cube) := next.all fun c => covered c cs

private theorem done_iff : done ds cs = true ↔ Refines ds cs := by
  simp only [done,List.all_eq_true,covered_iff]
  exact ⟨fun ok g ⟨c,hc,hg⟩ => ok c hc g hg,fun ok c hc g hg => ok g ⟨c,hc,hg⟩⟩

private def walk (edges : List Graph) : Nat → List Cube → Option (List Cube)
  | 0, _ => none
  | n+1, cs =>
    if cs.all check then
      let next := sweep cs edges
      if done next cs then some cs else walk edges n next
    else none

private def close (base : List Graph) :=
  let edges := seed base
  if edges.all Frontier.check then
    walk edges (volume base + 1) (sweep [] (shortcuts edges))
  else none

def optimize (base : List Graph) := close (cyclic base)

/-- Every path can be split into its first edge and a suffix, even
when the reference generated it using another parenthesization. -/
private theorem full_cover (ok : Valid base cs)
    (stop : Refines (sweep cs (seed base)) cs) :
    ∀ g ∈ saturate base, Dominated cs g := by
  have fixed (a : Graph) (ha : a ∈ seed base) : Refines (extend a cs) cs :=
    ((sweep_spec _ (seed_valid base) ok).2.2 a ha).trans stop
  have aux := saturate_induction (base := base)
    (P := fun a => Dominated cs a ∧ ∀ b, Dominated cs b →
      a.dst = b.src → Dominated cs (compose a b))
    (by
      intro a ha
      obtain ⟨q,hq,qa⟩ := seed_cover base a ha
      refine ⟨(fixed q hq _ (extend_iff.mpr (.inr rfl))).relax qa,?_⟩
      rintro b ⟨p,hp,pb⟩ ends
      have hit : Member (products q cs) (compose q p) :=
        products_iff.mpr ⟨p,hp,qa.dst.trans (ends.trans pb.src.symm),rfl⟩
      exact (fixed q hq _ (extend_iff.mpr (.inl hit))).relax (qa.compose pb))
    (by
      rintro a b ⟨_,pa⟩ ⟨hb,pb⟩ ends
      refine ⟨pa _ hb ends,fun c hc bc => ?_⟩
      rw [compose_assoc]
      exact pa _ (pb _ hc bc) ends)
  exact fun g hg => (aux g hg).1

/-- Reduce to the antichain argument only in the proof. No list of
represented graphs or minima is needed at runtime. -/
private theorem accept (valid : Valid base cs)
    (cover : ∀ g ∈ saturate base, Dominated cs g) (ok : cs.all check = true) :
    (saturate base).all passes = true := by
  classical
  let paths := (saturate base).filter fun g => decide (Member cs g)
  have sub : reduce [] paths ⊆ paths := by simpa using reduce_subset [] paths
  refine Anti.passes_of_cover (reduce_antichain empty_antichain paths)
    (fun _ hg => (List.mem_filter.mp (sub hg)).1) ?_ ?_
  · intro g hg
    obtain ⟨h,hit,le⟩ := cover g hg
    have mem : h ∈ paths := List.mem_filter.mpr ⟨valid h hit,decide_eq_true hit⟩
    exact (reduce_covers [] paths h (List.mem_append_right _ mem)).trans le
  · exact List.all_eq_true.mpr fun g hg =>
      (check_iff cs).mp ok g (of_decide_eq_true (List.mem_filter.mp (sub hg)).2)

open Classical in
/-- The finite universe appears only in this decreasing measure. -/
private noncomputable def uncovered (base : List Graph) (cs : List Cube) :=
  (universeOf base).filter fun g => decide (¬ Dominated cs g)

private theorem progress (valid : Valid base ds) (prior : Refines cs ds)
    (more : ¬ Refines ds cs) :
    (uncovered base ds).length < (uncovered base cs).length := by
  classical
  have split : uncovered base ds =
      (uncovered base cs).filter (fun g => decide (¬ Dominated ds g)) := by
    unfold uncovered
    rw [List.filter_filter]
    congr 1
    funext g
    by_cases h : Dominated cs g
    · simp [h,prior.lift h]
    · simp [h]
  obtain ⟨g,miss⟩ := Classical.not_forall.mp more
  obtain ⟨hit,old⟩ := Classical.not_imp.mp miss
  have mem := saturate_induction (base := base) (P := fun a => a ∈ universeOf base)
    (fun _ ha => base_subset base ha) (fun _ _ ha hb _ => compose_mem ha hb) g (valid g hit)
  rw [split]
  exact List.length_filter_lt_length_iff_exists.mpr
    ⟨g,List.mem_filter.mpr ⟨mem,decide_eq_true old⟩,
      fun bad => of_decide_eq_true bad ⟨g,hit,Sub.refl _⟩⟩

private def Correct (base : List Graph) : Option (List Cube) → Prop
  | none => (saturate base).all passes = false
  | some cs => (saturate base).all passes = true ∧ Valid base cs ∧
      ∀ g ∈ saturate base, Dominated cs g

private theorem walk_correct (fuel : Nat) (valid : Valid base cs)
    (bound : (uncovered base cs).length < fuel) :
    Correct base (walk (seed base) fuel cs) := by
  induction fuel generalizing cs with
  | zero => omega
  | succ n ih =>
    rw [walk]
    split
    · rename_i pass
      dsimp only
      split
      · rename_i idle
        have cover := full_cover valid (done_iff.mp idle)
        exact ⟨accept valid cover pass,valid,cover⟩
      · rename_i busy
        obtain ⟨next,prior,_⟩ := sweep_spec _ (seed_valid base) valid
        have drop := progress next prior (fun back => busy (done_iff.mpr back))
        exact ih next (Nat.lt_of_lt_of_le drop (Nat.le_of_lt_succ bound))
    · rename_i failed
      change (saturate base).all passes = false
      exact Bool.eq_false_iff.mpr fun ok => failed ((check_iff _).mpr
        (fun g hg => List.all_eq_true.mp ok g (valid g hg)))

private theorem correct (base : List Graph) : Correct base (close base) := by
  simp only [close]
  split
  case isFalse failed =>
    change (saturate base).all passes = false
    exact Bool.eq_false_iff.mpr fun ok => failed (List.all_eq_true.mpr fun g hg =>
      (Frontier.check_eq g).trans (List.all_eq_true.mp ok g (seed_valid base hg)))
  have init := sweep_spec _ (shortcuts_valid (seed_valid base))
    (show Valid base [] by simp [Valid,Member])
  refine walk_correct _ init.1 ?_
  rw [← volume_eq]
  exact Nat.lt_succ_of_le List.filter_sublist.length_le

/-- Exact equivalence for all finite graph inputs, including rejection.
In particular the finite search bound never causes a false rejection. -/
theorem optimize_eq (base : List Graph) :
    (optimize base).isSome = (saturate base).all passes := by
  rw [← prune_eq]
  have spec : Correct (cyclic base) (optimize base) := correct _
  cases h : optimize base <;> rw [h] at spec
  · exact Eq.symm spec
  · exact Eq.symm spec.1

theorem result (ok : optimize base = some cs) :
    (∀ g, Member cs g → g ∈ saturate base) ∧
    ∀ g ∈ saturate (cyclic base), Dominated cs g := by
  have spec : Correct (cyclic base) (optimize base) := correct _
  rw [ok] at spec
  exact ⟨fun g hg => pruned_subset base (spec.2.1 g hg),spec.2.2⟩

theorem covers_loops (ok : optimize base = some cs)
    (hg : g ∈ saturate base) (same : g.src = g.dst) : Dominated cs g :=
  (result ok).2 g (closed_walk hg same)

/-- The compressed result can retain extra points within a cube. It
contains every old minimum and covers exactly the same queries. -/
theorem preserves_minima {gs : List Graph} (ok : optimize base = some cs)
    (old : Anti.optimize base = some gs) :
    (∀ g ∈ gs, Member cs g) ∧ (∀ g, Dominated cs g ↔ Dominates gs g) := by
  have spec : Correct (cyclic base) (optimize base) := correct _
  rw [ok] at spec
  obtain ⟨minimal,_,cover⟩ := Anti.result old
  have back (g : Graph) (hit : Member cs g) := cover g (spec.2.1 g hit)
  have full : (SizeChange.optimize base).isSome = true := by
    rw [SizeChange.optimize_eq,← optimize_eq,ok]
    rfl
  obtain ⟨paths,found⟩ := Option.isSome_iff_exists.mp full
  have minima : ∀ g ∈ gs, Member cs g := by
    intro g hg
    have path := ((Anti.exact_minima old found g).mp hg).1
    have valid := (Frontier.result_mem (base := cyclic base) found g).mp path
    obtain ⟨a,ha,ag⟩ := spec.2.2 g valid
    obtain ⟨b,hb,ba⟩ := back a ha
    have eq := minimal.eq hb hg (ba.trans ag)
    subst b
    exact ag.antisymm ba ▸ ha
  refine ⟨minima,fun g => ⟨?_,?_⟩⟩
  · rintro ⟨a,ha,le⟩
    exact (back a ha).trans le
  · rintro ⟨a,ha,le⟩
    exact ⟨a,minima a ha,le⟩

#print axioms preserves_minima
#print axioms optimize_eq
#print axioms result
#print axioms covers_loops
end Risp.HandlerGroup.SizeChange.Symbolic
