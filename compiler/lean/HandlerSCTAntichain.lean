import HandlerSCTWork
import HandlerSCTMinima

/-!
Size-change closure up to subsumption. The frontier and the table
of generators retain only minimal graphs. Every retained graph is
an actual path. Coverage grows even when the table shrinks.
-/
namespace Risp.HandlerGroup.SizeChange.Anti

variable {base seen todo out : List Graph} {a b : Graph}

private theorem liftCover (h : Covers out seen) (ha : Dominates seen a) :
    Dominates out a := by
  obtain ⟨g,hg,ga⟩ := ha
  obtain ⟨f,hf,fg⟩ := h g hg
  exact ⟨f,hf,fg.trans ga⟩

/-- A retained graph cannot reappear after being replaced. -/
private theorem survivor (minimal : Antichain out) (h : Covers out seen)
    (old : Dominates seen a) (ha : a ∈ out) : a ∈ seen := by
  obtain ⟨g,hg,ga⟩ := old
  obtain ⟨f,hf,fg⟩ := h g hg
  have eq := minimal.eq hf ha (fg.trans ga)
  subst f
  exact ga.antisymm fg ▸ hg

private def Extended (base seen : List Graph) (a : Graph) : Prop :=
  ∀ b ∈ base, a.dst = b.src → Dominates seen (compose a b)

/-- One-step coverage for every surviving representative suffices
for every parenthesization of every path through the original edges. -/
private theorem full_cover (seed : Covers seen base)
    (step : ∀ a ∈ seen, Extended base seen a) : Covers seen (saturate base) := by
  have aux := saturate_induction (base := base)
    (P := fun b => Dominates seen b ∧ ∀ a, Dominates seen a →
      a.dst = b.src → Dominates seen (compose a b))
    (by
      intro b hb
      refine ⟨seed _ hb, ?_⟩
      rintro a ⟨g,hg,ga⟩ ends
      obtain ⟨p,hp,le⟩ := step g hg b hb (ga.dst.trans ends)
      exact ⟨p,hp,le.trans (ga.compose (Sub.refl b))⟩)
    (by
      rintro b c ⟨hb,pb⟩ ⟨_,pc⟩ bc
      refine ⟨pc b hb bc,fun a ha ab => ?_⟩
      rw [← compose_assoc]
      exact pc _ (pb a ha ab) bc)
  exact fun g hg => (aux g hg).1

/-- A weaker representative of a failing idempotent need not be
idempotent. Its square is weaker still. At a covered fixed point
minimality forces the square to equal the representative. -/
theorem passes_of_cover (minimal : Antichain seen) (valid : seen ⊆ saturate base)
    (cover : Covers seen (saturate base)) (ok : seen.all passes = true) :
    (saturate base).all passes = true := by
  apply List.all_eq_true.mpr
  intro g hg
  cases bad : passes g with
  | true => rfl
  | false =>
    obtain ⟨a,ha,ag⟩ := cover g hg
    have loop : a.dst = a.src := by
      have same : g.src = g.dst := by
        by_cases same : g.src = g.dst
        · exact same
        · simp [passes,same] at bad
      exact ag.dst.trans (same.symm.trans ag.src.symm)
    obtain ⟨p,hp,pa⟩ := cover _ (saturate_closed _ (valid ha) (valid ha) loop)
    have square := ag.square bad
    have eq := minimal.eq hp ha (pa.trans square)
    subst p
    have fail := ag.bad bad (square.antisymm pa)
    exact fail.symm.trans (List.all_eq_true.mp ok a ha)

private def seed (base : List Graph) := reduce [] base
private abbrev Index := Std.TreeMap String (List Graph)
private def index (base : List Graph) := bySource id (seed base)

private theorem seed_valid (base : List Graph) : seed base ⊆ base := by
  simpa only [seed,List.nil_append] using reduce_subset [] base

private theorem seed_cover (base : List Graph) : Covers (seed base) base :=
  fun b hb => reduce_covers [] base b (List.mem_append_right _ hb)

private theorem bucket {b : Graph} {s : String} :
    b ∈ (index base).getD s [] ↔ b ∈ seed base ∧ b.src = s := by
  simp only [index,bySource_eq,List.map_id,List.mem_filter,beq_iff_eq]

private structure Batch where
  live : List Graph
  count : Nat

/-- Merge products one bucket at a time. If an earlier product
already displaced a pending path, skip its extensions as well. -/
private def expand (idx : Index) (seen : List Graph) (count : Nat) : List Graph → Batch
  | [] => ⟨seen,count⟩
  | g :: more =>
    if g ∈ seen then
      let edges := idx.getD g.dst []
      expand idx (reduce seen (edges.map (compose g))) (count + edges.length) more
    else expand idx seen count more

private def fresh (seen out : List Graph) := out.filter (fun g => decide (g ∉ seen))

private def walk (idx : Index) : Nat → List Graph → List Graph → Nat → Frontier.Result
  | 0, _, _, n => ⟨none,n⟩
  | fuel+1, seen, todo, n =>
    if todo.all Frontier.check then
      let batch := expand idx seen n todo
      let add := fresh seen batch.live
      if add.isEmpty then ⟨some batch.live,batch.count⟩
      else walk idx fuel batch.live add batch.count
    else ⟨none,n⟩

private def close (base : List Graph) : Frontier.Result :=
  let start := seed base
  walk (index base) (volume base + 1) start start 0

def run (base : List Graph) : Frontier.Result := close (cyclic base)

def optimize (base : List Graph) : Option (List Graph) := (run base).outcome

/-- When the minimal generators are a single passing idempotent,
the search stops after one composition regardless of the input size. -/
theorem run_singleton (base : List Graph) (g : Graph) (seedEq : reduce [] (cyclic base) = [g])
    (loop : g.src = g.dst) (idem : compose g g = g) (pass : Frontier.check g = true) :
    run base = ⟨some [g],1⟩ := by
  have only : seed (cyclic base) = [g] := seedEq
  unfold run close
  dsimp only
  rw [walk]
  simp [only,pass,index,expand,bySource_eq,loop,idem,reduce_singleton,fresh]

private structure Advanced (base seen todo out : List Graph) : Prop where
  minimal : Antichain out
  valid : out ⊆ saturate base
  prior : Covers out seen
  step : ∀ a ∈ todo, a ∈ out → Extended base out a

private theorem expanded (minimal : Antichain seen) (valid : seen ⊆ saturate base)
    (pending : Covers seen todo) (n : Nat) :
    Advanced base seen todo (expand (index base) seen n todo).live := by
  induction todo generalizing seen n with
  | nil => exact ⟨minimal,valid,.refl _,by simp⟩
  | cons a rest ih =>
    have covered := pending a List.mem_cons_self
    have tail : Covers seen rest := fun g hg => pending g (.tail _ hg)
    rw [expand]
    split
    · rename_i ha
      let edges := (index base).getD a.dst []
      let products := edges.map (compose a)
      let next := reduce seen products
      have old : Covers next seen :=
        fun g hg => reduce_covers seen products g (List.mem_append_left _ hg)
      have paths : next ⊆ saturate base := by
        intro g hg
        rcases List.mem_append.mp (reduce_subset seen products hg) with h | h
        · exact valid h
        obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
        have edge := bucket.mp hb
        exact saturate_closed _ (valid ha) (mem_saturate (seed_valid base edge.1)) edge.2.symm
      have later := ih (reduce_antichain minimal products) paths (old.trans tail) (n + edges.length)
      refine ⟨later.minimal,later.valid,later.prior.trans old,?_⟩
      intro g hg retained
      rcases List.mem_cons.mp hg with rfl | more
      · intro b hb ends
        obtain ⟨q,hq,qb⟩ := seed_cover base b hb
        have member := bucket.mpr ⟨hq,qb.src.trans ends.symm⟩
        have hit : compose g q ∈ products := List.mem_map.mpr ⟨q,member,rfl⟩
        have smaller := reduce_covers seen products _ (List.mem_append_right _ hit)
        exact (liftCover later.prior smaller).trans ((Sub.refl g).compose qb)
      · exact later.step g more retained
    · rename_i removed
      have later := ih minimal valid tail n
      refine ⟨later.minimal,later.valid,later.prior,?_⟩
      intro g hg retained
      rcases List.mem_cons.mp hg with rfl | more
      · exact False.elim (removed (survivor later.minimal later.prior covered retained))
      · exact later.step g more retained

private structure Ready (base seen todo : List Graph) : Prop where
  minimal : Antichain seen
  valid : seen ⊆ saturate base
  initial : Covers seen base
  pending : todo ⊆ seen
  done : ∀ a ∈ seen, a ∉ todo → passes a = true ∧ Extended base seen a

private theorem Ready.advance (h : Ready base seen todo) (pass : todo.all Frontier.check = true)
    (step : Advanced base seen todo out) : Ready base out (fresh seen out) := by
  refine ⟨step.minimal, step.valid, step.prior.trans h.initial, List.filter_sublist.subset, ?_⟩
  intro a ha processed
  have old : a ∈ seen := by
    simpa [fresh,ha] using processed
  by_cases pending : a ∈ todo
  · exact ⟨(Frontier.check_eq a).symm.trans (List.all_eq_true.mp pass a pending),
      step.step a pending ha⟩
  · obtain ⟨ok,prev⟩ := h.done a old pending
    exact ⟨ok,fun b hb same => liftCover step.prior (prev b hb same)⟩

private theorem Ready.accept (h : Ready base seen []) :
    (saturate base).all passes = true ∧ Covers seen (saturate base) := by
  have ok := fun a ha => h.done a ha (by simp)
  have cover := full_cover h.initial (fun a ha => (ok a ha).2)
  exact ⟨passes_of_cover h.minimal h.valid cover
    (List.all_eq_true.mpr fun g hg => (ok g hg).1),cover⟩

/-- Count uncovered members only in the proof. The executable search
never builds this universe or retains the displaced graphs. -/
private def uncovered (base seen : List Graph) :=
  (universeOf base).filter (fun g => decide (¬ Dominates seen g))

private theorem progress (step : Advanced base seen todo out)
    (more : (fresh seen out).isEmpty ≠ true) :
    (uncovered base out).length < (uncovered base seen).length := by
  have split : uncovered base out =
      (uncovered base seen).filter (fun g => decide (¬ Dominates out g)) := by
    unfold uncovered
    rw [List.filter_filter]
    congr 1
    funext g
    by_cases h : Dominates seen g
    · simp [h,liftCover step.prior h]
    · simp [h]
  obtain ⟨g,hg⟩ := List.exists_mem_of_ne_nil _ (fun e => more (List.isEmpty_iff.mpr e))
  obtain ⟨retained,new⟩ := List.mem_filter.mp hg
  have absent := of_decide_eq_true new
  have old : ¬ Dominates seen g :=
    fun old => absent (survivor step.minimal step.prior old retained)
  have valid := saturate_induction (base := base) (P := fun a => a ∈ universeOf base)
    (fun _ ha => base_subset base ha) (fun _ _ ha hb _ => compose_mem ha hb) g (step.valid retained)
  rw [split]
  exact List.length_filter_lt_length_iff_exists.mpr
    ⟨g,List.mem_filter.mpr ⟨valid,decide_eq_true old⟩,
      fun miss => of_decide_eq_true miss (Dominates.of_mem retained)⟩

private def Correct (base : List Graph) : Option (List Graph) → Prop
  | none => (saturate base).all passes = false
  | some gs => (saturate base).all passes = true ∧ Antichain gs ∧
      gs ⊆ saturate base ∧ Covers gs (saturate base)

private theorem walk_correct (fuel : Nat) (h : Ready base seen todo)
    (bound : (uncovered base seen).length < fuel) (count : Nat) :
    Correct base (walk (index base) fuel seen todo count).outcome := by
  induction fuel generalizing seen todo count with
  | zero => omega
  | succ n ih =>
    rw [walk]
    split
    · rename_i pass
      have step := expanded h.minimal h.valid
        (show Covers seen todo from fun _ hg => .of_mem (h.pending hg)) count
      have next := h.advance pass step
      dsimp only
      split
      · rename_i idle
        rw [List.isEmpty_iff.mp idle] at next
        exact ⟨next.accept.1,step.minimal,step.valid,next.accept.2⟩
      · rename_i busy
        exact ih next (Nat.lt_of_lt_of_le (progress step busy) (Nat.le_of_lt_succ bound)) _
    · rename_i failed
      change (saturate base).all passes = false
      apply Bool.eq_false_iff.mpr
      intro ok
      exact failed (List.all_eq_true.mpr fun a ha => (Frontier.check_eq a).trans
        (List.all_eq_true.mp ok a (h.valid (h.pending ha))))

private theorem initial (base : List Graph) : Ready base (seed base) (seed base) :=
    ⟨reduce_antichain empty_antichain _,fun _ hg => mem_saturate (seed_valid base hg),
      seed_cover base,fun _ hg => hg,fun _ hg miss => False.elim (miss hg)⟩

private theorem correct (base : List Graph) : Correct base (close base).outcome := by
  exact walk_correct _ (initial base)
    (by rw [← volume_eq]; exact Nat.lt_succ_of_le List.filter_sublist.length_le) 0

/-- Keeping only the weakest incomparable paths preserves both
acceptance and rejection, even with arbitrary callback alternatives. -/
theorem optimize_eq (base : List Graph) :
    (optimize base).isSome = (saturate base).all passes := by
  rw [← prune_eq]
  have spec : Correct (cyclic base) (optimize base) := correct _
  cases h : optimize base <;> rw [h] at spec
  · exact Eq.symm spec
  · exact Eq.symm spec.1

theorem result {base gs : List Graph} (ok : optimize base = some gs) :
    Antichain gs ∧ gs ⊆ saturate base ∧ Covers gs (saturate (cyclic base)) := by
  have spec : Correct (cyclic base) (optimize base) := correct _
  rw [ok] at spec
  exact ⟨spec.2.1,fun _ ha => pruned_subset base (spec.2.2.1 ha),spec.2.2.2⟩

/-- The result is exactly the set obtained by minimizing the old
frontier's closure, independent of the order of graph discovery. -/
theorem exact_minima {base gs full : List Graph} (ok : optimize base = some gs)
    (old : SizeChange.optimize base = some full) (g : Graph) :
    g ∈ gs ↔ g ∈ full ∧ ∀ h ∈ full, Sub h g → h = g := by
  have spec : Correct (cyclic base) (optimize base) := correct _
  rw [ok] at spec
  obtain ⟨_,minimal,valid,cover⟩ := spec
  have same := Frontier.result_mem (base := cyclic base) old
  constructor
  · intro hg
    refine ⟨(same _).mpr (valid hg), ?_⟩
    intro h hh le
    obtain ⟨f,hf,fh⟩ := cover h ((same _).mp hh)
    have eq := minimal.eq hf hg (fh.trans le)
    subst f
    exact le.antisymm fh
  · rintro ⟨hg,low⟩
    obtain ⟨h,hh,le⟩ := cover g ((same _).mp hg)
    exact low h ((same _).mpr (valid hh)) le ▸ hh

theorem retained_bound {base gs full : List Graph} (ok : optimize base = some gs)
    (old : SizeChange.optimize base = some full) : gs.length ≤ full.length :=
  size_le (result ok).1.nodup (fun g hg => ((exact_minima ok old g).mp hg).1)

theorem covers_loops {base gs : List Graph} (ok : optimize base = some gs)
    {g : Graph} (hg : g ∈ saturate base) (same : g.src = g.dst) : Dominates gs g :=
  (result ok).2.2 g (closed_walk hg same)


/-- Recover the attempted pairs only in the proof. An earlier
insertion can displace a later path within the same frontier. -/
private def pairs (idx : Index) (xs : List Graph) :=
  xs.flatMap fun a => (idx.getD a.dst []).map (Prod.mk a)

private theorem layer_cost (idx : Index) (seen todo : List Graph) (n : Nat) :
    ∃ xs, List.Sublist xs todo ∧
      (expand idx seen n todo).count = n + (pairs idx xs).length := by
  induction todo generalizing seen n with
  | nil => exact ⟨[],by simp [expand,pairs]⟩
  | cons a rest ih =>
    rw [expand]
    split
    · obtain ⟨xs,sub,cost⟩ := ih (reduce seen ((idx.getD a.dst []).map (compose a)))
        (n + (idx.getD a.dst []).length)
      exact ⟨a :: xs,sub.cons_cons _,by rw [cost]; simp [pairs,Nat.add_assoc]⟩
    · obtain ⟨xs,sub,cost⟩ := ih seen n
      exact ⟨xs,sub.cons _,cost⟩

/-- Later rounds cannot reintroduce a processed path, even after
its representative was removed by a weaker path. -/
private theorem schedule (fuel : Nat) (h : Ready base seen todo) (nd : todo.Nodup) (n : Nat) :
    ∃ xs : List Graph, xs.Nodup ∧ xs ⊆ saturate base ∧
      (∀ g ∈ xs, ¬ Dominates seen g ∨ g ∈ todo) ∧
      (walk (index base) fuel seen todo n).extensions = n + (pairs (index base) xs).length := by
  induction fuel generalizing seen todo n with
  | zero => exact ⟨[],by simp [walk,pairs]⟩
  | succ n ih =>
    rw [walk]
    split
    · rename_i pass
      have step := expanded h.minimal h.valid
        (show Covers seen todo from fun _ hg => .of_mem (h.pending hg)) n
      have next := h.advance pass step
      obtain ⟨ys,sub,cost⟩ := layer_cost (index base) seen todo n
      have valid : ys ⊆ saturate base := fun _ hg => h.valid (h.pending (sub.subset hg))
      dsimp only
      split
      · exact ⟨ys,nd.sublist sub,valid,fun _ hg => Or.inr (sub.subset hg),cost⟩
      · obtain ⟨xs,once,good,old,count⟩ := ih next
          (step.minimal.nodup.sublist List.filter_sublist) (expand (index base) seen n todo).count
        have new (g : Graph) (hg : g ∈ xs) : ¬ Dominates seen g := by
          intro known
          have freshG := (old g hg).resolve_left (fun no => no (liftCover step.prior known))
          obtain ⟨live,absent⟩ := List.mem_filter.mp freshG
          exact of_decide_eq_true absent (survivor step.minimal step.prior known live)
        refine ⟨ys ++ xs, List.nodup_append.mpr ⟨nd.sublist sub,once,?_⟩,
          List.append_subset.mpr ⟨valid,good⟩, ?_, ?_⟩
        · rintro g hg _ hp rfl
          exact new _ hp (.of_mem (h.pending (sub.subset hg)))
        · intro g hg
          exact (List.mem_append.mp hg).elim
            (fun h => Or.inr (sub.subset h)) (fun h => Or.inl (new _ h))
        · rw [count,cost]
          simp [pairs,List.flatMap_append,Nat.add_assoc]
    · exact ⟨[],by simp [pairs]⟩

/-- Even with evictions, every attempted product is charged to a
distinct compatible pair in the final reference round. -/
theorem extension_bound (base : List Graph) :
    let full := saturate base
    (run base).extensions ≤
      (full.flatMap fun a => (full.filter (fun b => a.dst == b.src)).map (Prod.mk a)).length := by
  let edges := cyclic base
  have init := initial edges
  obtain ⟨xs,once,valid,_,cost⟩ := schedule (volume edges + 1) init init.minimal.nodup 0
  change (close edges).extensions ≤ _
  change (close edges).extensions = 0 + _ at cost
  rw [cost,Nat.zero_add]
  refine size_le (Frontier.distinct_pairs (fun a => (index edges).getD a.dst []) ?_ once) ?_
  · intro a
    rw [index,bySource_eq,List.map_id]
    exact init.minimal.nodup.filter _
  · intro p hp
    obtain ⟨a,ha,hp⟩ := List.mem_flatMap.mp hp
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hp
    have edge := bucket.mp hb
    exact List.mem_flatMap.mpr ⟨a,pruned_subset base (valid ha),
      List.mem_map.mpr ⟨b,List.mem_filter.mpr
      ⟨mem_saturate (cyclic_subset base (seed_valid edges edge.1)), beq_iff_eq.mpr edge.2.symm⟩,rfl⟩⟩

#print axioms extension_bound
#print axioms exact_minima
#print axioms optimize_eq
#print axioms result
#print axioms covers_loops
end Risp.HandlerGroup.SizeChange.Anti
