import HandlerSCTClosure
import HandlerSCTOrder

/-!
Extend each new path by just one original edge. Associativity turns
closure under these right extensions into closure under arbitrary
composition. Never expand an already processed path again.
-/
namespace Risp.HandlerGroup.SizeChange
namespace Frontier

/-- A self-graph fails exactly when every known arc reads a
source slot which itself maps weakly to the same slot. Check this
directly, without constructing the square or a list of indices. -/
def fixed (xs : List Arc) : Arc → Bool
  | none => true
  | some (k,_) => decide (xs[k]? = some (some (k,false)))

def check (g : Graph) : Bool :=
  if g.src = g.dst then !(g.arcs.all (fixed g.arcs)) else true

theorem fixed_iff (g : Graph) :
    g.arcs.all (fixed g.arcs) = true ↔ compose g g = g ∧
      ∀ k : Nat, g.arcs[k]? ≠ some (some (k,true)) := by
  have idem : compose g g = g ↔ ∀ a ∈ g.arcs, follow g.arcs a = a := by
    constructor
    · intro eq
      have h : g.arcs.map (follow g.arcs) = g.arcs.map id := by
        rw [List.map_id]
        exact congrArg Graph.arcs eq
      exact List.map_inj_left.mp h
    · intro h
      have eq : g.arcs.map (follow g.arcs) = g.arcs.map id := List.map_inj_left.mpr h
      rw [List.map_id] at eq
      rw [compose,eq]
  rw [idem,List.all_eq_true]
  constructor
  · intro h
    constructor
    · rintro (_ | ⟨k,b⟩) mem
      · rfl
      · have atK : g.arcs[k]? = some (some (k,false)) := of_decide_eq_true (h _ mem)
        simp [follow,atK]
    · intro k strict
      have weak : g.arcs[k]? = some (some (k,false)) :=
        of_decide_eq_true (h _ (List.mem_of_getElem? strict))
      simp [weak] at strict
  · rintro ⟨h,weak⟩ (_ | ⟨k,b⟩) mem
    · rfl
    · have eq := h _ mem
      rw [follow] at eq
      split at eq
      · rename_i j prior hit
        have same : j = k := by simpa using congrArg (Option.map Prod.fst) eq
        subst j
        cases prior
        · exact decide_eq_true hit
        · exact False.elim (weak _ hit)
      · contradiction

theorem check_eq (g : Graph) : check g = passes g := by
  by_cases ends : g.src = g.dst
  · have diag : ((List.range g.arcs.length).any fun k =>
        decide (g.arcs[k]? = some (some (k,true)))) = false ↔
        ∀ k : Nat, g.arcs[k]? ≠ some (some (k,true)) := by
      rw [List.any_eq_false]
      constructor
      · intro h k hit
        have no := h k (List.mem_range.mpr (List.getElem?_eq_some_iff.mp hit).choose)
        simp [hit] at no
      · exact fun h k _ hit => h k (of_decide_eq_true hit)
    suffices check g = false ↔ passes g = false by
      cases h₁ : check g <;> cases h₂ : passes g <;> simp_all
    rw [check,if_pos ends,Bool.not_eq_false',fixed_iff,passes]
    split
    · rename_i ok
      rw [diag, and_iff_right ok.2]
    · rename_i miss
      simp [show compose g g ≠ g from fun eq => miss ⟨ends,eq⟩]
  · simp [check,passes,ends]

/-- One bucket of distinct outgoing edges per source. The table
is built once, before walking any path. -/
private abbrev Outgoing := Std.TreeMap String (List Graph)

private def index (base : List Graph) : Outgoing := bySource id base.eraseDups

private theorem index_eq (base : List Graph) (s : String) :
    (index base).getD s [] = base.eraseDups.filter (fun a => a.src == s) := by
  simp only [index, bySource_eq, List.map_id]

private theorem bucket {s : String} {b : Graph} {base : List Graph} :
    b ∈ (index base).getD s [] ↔ b ∈ base ∧ s = b.src := by
  simp only [index_eq,List.mem_eraseDups,List.mem_filter,beq_iff_eq]
  exact and_congr_right fun _ => eq_comm

private def extend (next : Outgoing) (todo : List Graph) : List Graph :=
  todo.flatMap fun a => (next.getD a.dst []).map (compose a)

private def unseen (seen candidates : List Graph) : List Graph :=
  (candidates.filter (fun g => decide (g ∉ seen))).eraseDups

private theorem fresh_iff {g : Graph} {base seen todo : List Graph} :
    g ∈ unseen seen (extend (index base) todo) ↔
      (∃ a ∈ todo, ∃ b ∈ base, a.dst = b.src ∧ compose a b = g) ∧ g ∉ seen := by
  simp [unseen, List.mem_eraseDups, extend, bucket, and_assoc]

/-- A set containing all generators and closed under right extension
contains every parenthesization of every nonempty composable word. -/
theorem right_closed {base seen : List Graph} (init : base ⊆ seen)
    (step : ∀ a ∈ seen, ∀ b ∈ base, a.dst = b.src → compose a b ∈ seen) :
    saturate base ⊆ seen := by
  have aux := saturate_induction (base := base)
    (P := fun b => b ∈ seen ∧ ∀ a ∈ seen, a.dst = b.src → compose a b ∈ seen)
    (fun b hb => ⟨init hb,fun a ha => step a ha b hb⟩)
    (by
      rintro b c ⟨hb,pb⟩ ⟨_,pc⟩ bc
      refine ⟨pc b hb bc, fun a ha ab => ?_⟩
      rw [← compose_assoc]
      exact pc _ (pb a ha ab) bc)
  exact fun g hg => (aux g hg).1

/-- The counter measures compatible extensions, not the diagonal
checks. It counts candidates before deduplication. -/
structure Result where
  outcome : Option (List Graph)
  extensions : Nat
  deriving Repr

private def walk (next : Outgoing) :
    Nat → List Graph → List Graph → Nat → Result
  | 0, _, _, n => ⟨none,n⟩
  | fuel+1, seen, todo, n =>
    if todo.all check then
      let products := extend next todo
      let count := n + products.length
      let add := unseen seen products
      if add.isEmpty then ⟨some seen,count⟩ else walk next fuel (add ++ seen) add count
    else ⟨none,n⟩

def run (base : List Graph) : Result :=
  let seed := base.eraseDups
  walk (index base) (volume base + 1) seed seed 0

private def Correct (base : List Graph) (answer : Option (List Graph)) : Prop :=
  match answer with
  | none => (saturate base).all passes = false
  | some gs => (saturate base).all passes = true ∧ ∀ g, g ∈ gs ↔ g ∈ saturate base

/-- Every path outside the frontier has already passed the test and
all its one-edge extensions are known. -/
private structure Ready (base seen todo : List Graph) : Prop where
  seed : base ⊆ seen
  valid : seen ⊆ saturate base
  pending : todo ⊆ seen
  done : ∀ a ∈ seen, a ∉ todo →
    passes a = true ∧ ∀ b ∈ base, a.dst = b.src → compose a b ∈ seen

variable {base seen todo : List Graph}

private theorem Ready.reject (h : Ready base seen todo) (bad : ¬ todo.all check = true) :
    Correct base none := by
  change (saturate base).all passes = false
  apply Bool.eq_false_iff.mpr
  intro good
  exact bad (List.all_eq_true.mpr fun g hg => (check_eq g).trans
    (List.all_eq_true.mp good g (h.valid (h.pending hg))))

private theorem Ready.process (h : Ready base seen todo) (pass : todo.all check = true)
    {out : List Graph} (prior : seen ⊆ out)
    (more : unseen seen (extend (index base) todo) ⊆ out)
    (a : Graph) (ha : a ∈ seen) :
    passes a = true ∧ ∀ b ∈ base, a.dst = b.src → compose a b ∈ out := by
  by_cases new : a ∈ todo
  · refine ⟨(check_eq a).symm.trans (List.all_eq_true.mp pass a new), ?_⟩
    intro b hb ends
    by_cases known : compose a b ∈ seen
    · exact prior known
    · exact more (fresh_iff.mpr ⟨⟨a,new,b,hb,ends,rfl⟩,known⟩)
  · have old := h.done a ha new
    exact ⟨old.1,fun b hb ends => prior (old.2 b hb ends)⟩

private theorem Ready.accept (h : Ready base seen todo) (pass : todo.all check = true)
    (idle : (unseen seen (extend (index base) todo)).isEmpty = true) :
    Correct base (some seen) := by
  have done := h.process pass (out := seen) (fun _ hx => hx) (by simp [List.isEmpty_iff.mp idle])
  have all := right_closed h.seed fun a ha => (done a ha).2
  exact ⟨List.all_eq_true.mpr fun a ha => (done a (all ha)).1, fun _ => ⟨fun hmem => h.valid hmem, fun hmem => all hmem⟩⟩

private theorem Ready.advance (h : Ready base seen todo) (pass : todo.all check = true) :
    let add := unseen seen (extend (index base) todo)
    Ready base (add ++ seen) add := by
  intro add
  have prior : seen ⊆ add ++ seen := fun _ => List.mem_append_right _
  have next : add ⊆ add ++ seen := fun _ => List.mem_append_left _
  refine ⟨fun _ ha => prior (h.seed ha), ?_, next, ?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with new | old
    · obtain ⟨⟨a,ha,b,hb,ends,rfl⟩,_⟩ := fresh_iff.mp new
      exact saturate_closed _ (h.valid (h.pending ha)) (mem_saturate hb) ends
    · exact h.valid old
  · intro g hg done
    exact h.process pass prior next g ((List.mem_append.mp hg).resolve_left done)

private theorem walk_correct (fuel : Nat) (h : Ready base seen todo)
    (bound : (missing (universeOf base) seen).length < fuel) (count : Nat) :
    Correct base (walk (index base) fuel seen todo count).outcome := by
  induction fuel generalizing seen todo count with
  | zero => omega
  | succ n ih =>
    rw [walk]
    split
    · rename_i pass
      dsimp only
      split
      · exact h.accept pass ‹_›
      · rename_i busy
        let add := unseen seen (extend (index base) todo)
        obtain ⟨g,hg⟩ := List.exists_mem_of_ne_nil (l := add) (fun eq => busy (List.isEmpty_iff.mpr eq))
        have next := h.advance pass
        have mem : g ∈ saturate base := next.valid (List.mem_append_left _ hg)
        have valid := saturate_induction (base := base) (P := fun g => g ∈ universeOf base)
          (fun _ ha => base_subset base ha) (fun _ _ ha hb _ => compose_mem ha hb) g mem
        have smaller := decreases valid (fresh_iff.mp hg).2 hg
        exact ih next (Nat.lt_of_lt_of_le smaller (Nat.le_of_lt_succ bound)) _
    · exact h.reject ‹_›

private theorem correct (base : List Graph) : Correct base (run base).outcome := by
  have start : Ready base base.eraseDups base.eraseDups :=
    ⟨fun _ h => List.mem_eraseDups.mpr h, fun _ h => mem_saturate (List.mem_eraseDups.mp h),
      fun _ h => h,fun _ h miss => False.elim (miss h)⟩
  exact walk_correct _ start (by rw [← volume_eq]; exact Nat.lt_succ_of_le List.filter_sublist.length_le) 0

theorem verdict (base : List Graph) :
    (run base).outcome.isSome = (saturate base).all passes := by
  have spec := correct base
  cases h : (run base).outcome <;> rw [h] at spec
  · exact Eq.symm spec
  · exact Eq.symm spec.1

theorem result_mem {gs : List Graph} (ok : (run base).outcome = some gs) (g : Graph) :
    g ∈ gs ↔ g ∈ saturate base := by
  have spec := correct base
  rw [ok] at spec
  exact spec.2 g


/-- A duplicate in the input or two paths with the same product
must not cause the next frontier to expand that graph twice. -/
private theorem unique (gs : List Graph) : gs.eraseDups.Nodup := by
  match gs with
  | [] => simp
  | g :: rest =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups], unique _⟩
termination_by gs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

/-- Reconstruct the list of expanded paths in the proof only. An
early exit may omit a frontier, but never introduces a second visit. -/
private theorem expanded (fuel : Nat) (h : Ready base seen todo) (nd : todo.Nodup) (n : Nat) :
    ∃ xs : List Graph, xs.Nodup ∧ xs ⊆ saturate base ∧
      (∀ a ∈ xs, a ∈ seen → a ∈ todo) ∧
      (walk (index base) fuel seen todo n).extensions = n + (extend (index base) xs).length := by
  induction fuel generalizing seen todo n with
  | zero => exact ⟨[],by simp [walk,extend]⟩
  | succ fuel ih =>
    rw [walk]
    split
    · rename_i pass
      dsimp only
      split
      · exact ⟨todo,nd,fun _ ha => h.valid (h.pending ha), fun _ ha _ => ha,rfl⟩
      · obtain ⟨xs,once,valid,old,count⟩ := ih (h.advance pass) (unique _) _
        refine ⟨todo ++ xs, List.nodup_append.mpr ⟨nd,once,?_⟩,
          List.append_subset.mpr ⟨fun _ ha => h.valid (h.pending ha),valid⟩, ?_, ?_⟩
        · rintro a ha _ hb rfl
          exact (fresh_iff.mp (old _ hb (List.mem_append_right _ (h.pending ha)))).2 (h.pending ha)
        · intro a ha known
          rcases List.mem_append.mp ha with current | later
          · exact current
          · exact False.elim ((fresh_iff.mp (old _ later (List.mem_append_right _ known))).2 known)
        · rw [count]
          simp [extend,List.flatMap_append,Nat.add_assoc]
    · exact ⟨[],by simp [extend]⟩

private def pairs (base xs : List Graph) : List (Graph × Graph) :=
  xs.flatMap fun a => ((index base).getD a.dst []).map (Prod.mk a)

theorem distinct_pairs (next : Graph → List Graph) (unique : ∀ a, (next a).Nodup)
    {xs : List Graph} (once : xs.Nodup) :
    (xs.flatMap fun a => (next a).map (Prod.mk a)).Nodup := by
  refine List.pairwise_flatMap.mpr ⟨?_, ?_⟩
  · intro a _
    exact List.Pairwise.map _ (fun x y ne eq => ne (congrArg Prod.snd eq)) (unique a)
  · apply List.Pairwise.imp _ once
    intro a b ne x hx y hy eq
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
    exact ne (congrArg Prod.fst eq)

private theorem unique_pairs (xs : List Graph) (once : xs.Nodup) :
    (pairs base xs).Nodup := by
  apply distinct_pairs _ _ once
  intro a
  rw [index_eq]
  exact (unique base).filter _

/-- Every counted extension corresponds to a distinct, composable
pair of a reachable path and an original edge. -/
theorem accounting (base : List Graph) :
    ∃ attempts : List (Graph × Graph), attempts.Nodup ∧
      attempts.length = (run base).extensions ∧
      ∀ p ∈ attempts, p.1 ∈ saturate base ∧ p.2 ∈ base ∧ p.1.dst = p.2.src := by
  have start : Ready base base.eraseDups base.eraseDups :=
    ⟨fun _ h => List.mem_eraseDups.mpr h, fun _ h => mem_saturate (List.mem_eraseDups.mp h),
      fun _ h => h,fun _ h miss => False.elim (miss h)⟩
  obtain ⟨xs,once,valid,_,cost⟩ := expanded (volume base + 1) start (unique _) 0
  refine ⟨pairs base xs, unique_pairs xs once, ?_, ?_⟩
  · unfold run
    rw [cost]
    simp [pairs,extend,List.length_flatMap]
  · intro p hp
    obtain ⟨a,ha,mem⟩ := List.mem_flatMap.mp hp
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
    exact ⟨valid ha,bucket.mp hb⟩

#print axioms accounting
#print axioms verdict
#print axioms result_mem
end Frontier
end Risp.HandlerGroup.SizeChange
