import CallRegions

/-!
Resource safety for the control projection of a checked source definition.
Branches may choose any lexical arm. A call accounts for evaluation of the
actuals and the caller-side dispatch, with the callee checked separately.
The graph store tracks initialized leaves, not the payloads of runtime values.
-/
namespace Risp.Core.Graph.SoundPaths
open Positions
open Risp.Flow (Place Within Overlap Present MemStep)
open Risp.Loans (Intact Compatible Step legal checker_parts)
open Risp.Machine.CallRegions (UntilDispatch pending_live)

variable {c : FlowProof} {s t : AbstractState c} {b : Builder}

/-- Both monitors are ready at the very same program point. In particular,
the memory and loan steps are conclusions, never assumptions on the path. -/
structure Ready (c : FlowProof) (s : AbstractState c) : Prop where
  present : Present ((c.graph.memory.graph c.known).must s.pc) s.store
  intact : Intact c.graph.loans (c.live s.pc) s.handles
  compatible : Compatible c.graph.loans (c.live s.pc)
  permitted : legal c.graph.loans (c.live s.pc) (c.graph.loans.event s.pc) = true
  memory : ∃ out, MemStep c.graph.memory.addr (c.graph.memory.op s.pc) s.store out
  loans : ∃ out, Step (c.graph.loans.event s.pc) s.handles out

private theorem blank (matched : Matches entry b c.graph) :
    Present (fun l => c.graph.memory.initialized l = true) (initial c).store := by
  intro l h
  simp [matched.noInitialized l] at h

theorem ready (matched : Matches entry b c.graph) (reach : Reached c s) : Ready c s := by
  obtain ⟨present,memory⟩ := safe_memory_prefix c (blank matched) reach.memory
  obtain ⟨intact,loans⟩ := safe_loan_prefix c reach.loans
  exact ⟨present,intact,Risp.Loans.live_authorities_compatible c.protectedLoans reach.loans,
    (checker_parts c.protectedLoans).2.2 _,memory,loans⟩

/-- This checks overlap of the actual targets held in the monitor, including
narrowed views, even when their declared footprints are larger. -/
theorem Ready.shared_overlap (ok : Ready c s) {a d : Fin c.graph.handles} {p q : Place}
    (different : a ≠ d) (la : c.live s.pc a = true) (ld : c.live s.pc d = true)
    (ha : s.handles a = some p) (hd : s.handles d = some q) (overlap : Overlap p q) :
    (c.graph.loans.table a).unique = false ∧ (c.graph.loans.table d).unique = false := by
  obtain ⟨_,ea,insideA⟩ := ok.intact a la
  obtain ⟨_,ed,insideD⟩ := ok.intact d ld
  cases ea.symm.trans ha
  cases ed.symm.trans hd
  exact ok.compatible a d different la ld (Risp.Flow.footprint_overlap insideA insideD overlap)

/-- An owner access overlapping a live target must be a read through a
shared footprint. In particular moves and replacements cannot overlap it. -/
theorem Ready.owner (ok : Ready c s) {g : Fin c.graph.handles} {p q : Place}
    (event : c.graph.loans.event s.pc = .owner p exclusive)
    (live : c.live s.pc g = true) (actual : s.handles g = some q) (overlap : Overlap p q) :
    exclusive = false ∧ (c.graph.loans.table g).unique = false := by
  obtain ⟨_,issued,withinTarget⟩ := ok.intact g live
  cases issued.symm.trans actual
  have clash := Risp.Flow.footprint_overlap (show Within p p from ⟨rfl,List.prefix_refl _⟩)
    withinTarget overlap
  have perm := ok.permitted
  simp only [event,legal,decide_eq_true_eq] at perm
  have allowed := perm g live (by simp)
  have either : (Risp.Loans.within p (c.graph.loans.table g).place ||
      Risp.Loans.within (c.graph.loans.table g).place p) = true := by
    simpa [Risp.Loans.within,List.isPrefixOf_iff_prefix,Overlap,Within] using clash
  simpa [Risp.Loans.allowed,either] using allowed

/-- A handle write has a unique live authority. Together with shared_overlap
this excludes any different live handle overlapping its target. -/
theorem Ready.write (ok : Ready c s) {g : Fin c.graph.handles}
    (event : c.graph.loans.event s.pc = .use g true) :
    c.live s.pc g = true ∧ (c.graph.loans.table g).unique = true ∧
    ∃ q, s.handles g = some q ∧ Within q (c.graph.loans.table g).place := by
  have live : c.live s.pc g = true := by
    rw [(checker_parts c.protectedLoans).2.1]
    simp [event,Risp.Loans.uses]
  have perm := ok.permitted
  simp [event,legal] at perm
  exact ⟨live,perm.1,ok.intact g live⟩

/-- A pin is already present and shared before dispatch, throughout any
remaining arguments that do not issue its identity again. The dispatch
point itself is the zero-length case of UntilDispatch. -/
theorem Ready.pending (ok : Ready c s) {g : Fin c.graph.handles}
    (path : UntilDispatch c.graph.loans g s.pc) :
    c.live s.pc g = true ∧ (c.graph.loans.table g).unique = false ∧
    ∃ q, s.handles g = some q ∧ Within q (c.graph.loans.table g).place := by
  have live := pending_live c.protectedLoans path
  refine ⟨live,?_,ok.intact g live⟩
  generalize s.pc = i at path
  induction path with
  | @stop i ids event mem =>
    have perm := (checker_parts c.protectedLoans).2.2 i
    rw [event] at perm
    simp only [legal] at perm
    simpa using List.all_eq_true.mp perm g mem
  | before _ _ _ ih => exact ih

/-- A lexical continuation and the two checked tables agree on the next
instruction. The same invariant applies at the terminal node. -/
structure Aligned (c : FlowProof) (b : Builder) (pending : List Region) (s : AbstractState c) : Prop where
  cursor : Cursor b.nodes 0 pending s.pc.val
  reached : Reached c s
  safe : Ready c s

theorem start (pos : BodyPosition p f c r entry b) : Aligned c b [r] (initial c) := by
  have reach : Reached c (initial c) := ⟨.start,by
    show Risp.Loans.Reach c.graph.loans c.graph.memory.entry _
    rw [← pos.resolution.loanEntry]
    exact .start⟩
  refine ⟨?_,reach,ready pos.resolution reach⟩
  change Cursor b.nodes 0 [r] c.graph.memory.entry.val
  rw [pos.resolution.memoryEntry]
  exact .push pos.located .done

/-- Every lexical step, including each arm of a choice, can be taken
without restarting earlier steps or changing the state at the branch. -/
theorem Aligned.progress (here : Aligned c b src s) (matched : Matches entry b c.graph)
    (move : Advance src e dst) :
    ∃ t, CheckedLink c s e t ∧ Aligned c b dst t := by
  obtain ⟨j,edge,cursor⟩ := cursor_step here.cursor move
  obtain ⟨t,idx,link,reach⟩ := checked_link matched (blank matched) edge s rfl here.reached
  exact ⟨t,link,idx ▸ cursor,reach,ready matched reach⟩

/-- A nonempty lexical continuation always has a synchronized next step. -/
theorem Aligned.next (here : Aligned c b (r :: rest) s) (matched : Matches entry b c.graph) :
    ∃ e dst t, Advance (r :: rest) e dst ∧ CheckedLink c s e t ∧ Aligned c b dst t := by
  have can : ∃ e dst, Advance (r :: rest) e dst := by
    cases r with
    | empty => exact ⟨_,_,.empty⟩
    | seq => exact ⟨_,_,.seq⟩
    | action => exact ⟨_,_,.action⟩
    | choice _ _ arms =>
      cases arms with
      | last => exact ⟨_,_,.choice .last⟩
      | more => exact ⟨_,_,.choice .first⟩
  obtain ⟨e,dst,move⟩ := can
  obtain ⟨t,link,after⟩ := here.progress matched move
  exact ⟨e,dst,t,move,link,after⟩

/-- The end of the lexical continuation is the graph exit. Dead descriptor
slots need not be cleared, but none of them is live. -/
theorem Aligned.finished (here : Aligned c b [] s) (pos : BodyPosition p f c r entry b) :
    s.pc.val = 0 ∧ c.graph.memory.succ s.pc = [] ∧ c.graph.loans.succ s.pc = [] ∧
    ∀ g, c.live s.pc g = false := by
  have idx : s.pc.val = 0 := by
    have cur := here.cursor
    generalize s.pc.val = i at cur ⊢
    cases cur
    rfl
  obtain ⟨point,loc,edges,event,_⟩ := pos.resolution.points s.pc
  rw [idx,pos.terminal] at loc
  cases loc
  have done : c.graph.memory.succ s.pc = [] := by simpa [exitPoint] using edges
  have stop := (pos.resolution.edges s.pc).trans done
  have idle : c.graph.loans.event s.pc = .pass := by
    cases tag : c.graph.loans.event s.pc <;> simp [tag,rawEvent,exitPoint] at event ⊢
  refine ⟨idx,done,stop,fun g => ?_⟩
  rw [(checker_parts c.protectedLoans).2.1]
  simp [idle,stop,Risp.Loans.uses]

/-- A single path witnesses safety at every prefix, including silent
sequence decomposition and the state after the final event. -/
inductive Run (c : FlowProof) (b : Builder) :
    List Region → AbstractState c → List (Option Label) → List Region → AbstractState c → Prop where
  | nil : Aligned c b src a → Run c b src a [] src a
  | cons : Aligned c b src a → Advance src e mid → CheckedLink c a e v →
      Run c b mid v es dst u → Run c b src a (e :: es) dst u

theorem Run.checked (run : Run c b src s es dst t) :
    CheckedWalk c s es t ∧ Aligned c b dst t := by
  induction run with
  | nil h => exact ⟨.nil,h⟩
  | cons _ _ link _ ih => exact ⟨.cons link ih.1,ih.2⟩

/-- Inspect an arbitrary intermediate point of this very execution. -/
theorem Run.split (run : Run c b src s (xs ++ ys) dst t) :
    ∃ mid v, Run c b src s xs mid v ∧ Aligned c b mid v ∧ Run c b mid v ys dst t := by
  induction xs generalizing src s with
  | nil =>
    have here : Aligned c b src s := by
      cases run with
      | nil h | cons h => exact h
    exact ⟨_,_,.nil here,here,run⟩
  | cons e xs ih =>
    cases run with
    | cons h move link rest =>
      obtain ⟨mid,v,left,ok,right⟩ := ih rest
      exact ⟨mid,v,.cons h move link left,ok,right⟩

theorem Aligned.follow (here : Aligned c b src s) (matched : Matches entry b c.graph)
    (path : Advances src es dst) : ∃ t, Run c b src s es dst t := by
  induction path generalizing s with
  | nil => exact ⟨_,.nil here⟩
  | cons move _ ih =>
    obtain ⟨mid,link,next⟩ := here.progress matched move
    obtain ⟨last,tail⟩ := ih next
    exact ⟨last,.cons here move link tail⟩

private theorem kept_after_invalidation {env : Risp.Loans.Handles h} {g : Fin h}
    (retained : Risp.Loans.invalidate env p auth g = some q) : env g = some q := by
  unfold Risp.Loans.invalidate at retained
  split at retained
  · exact retained
  · cases old : env g with
    | none => simp [old] at retained
    | some place =>
      simp only [old] at retained
      split at retained
      · contradiction
      · exact retained

private theorem kept_after_step {env out : Risp.Loans.Handles h} {g : Fin h}
    (step : Step e env out) (noIssue : Risp.Loans.defines e g = false)
    (retained : out g = some q) : env g = some q := by
  cases step with
  | pass | ownerRead | read | dispatch => exact retained
  | ownerWrite | write => exact kept_after_invalidation retained
  | issue =>
    simp only [Risp.Loans.defines,beq_eq_false_iff_ne] at noIssue
    simpa [Ne.symm noIssue] using retained

/-- A previously evaluated shared actual keeps *the same target* through
each suffix leading to dispatch. The only side condition is syntactic and
excludes issuing that identity again in the suffix. -/
theorem Run.pin (run : Run c b src s es dst t) {g : Fin c.graph.handles}
    (noIssue : ∀ m p, some (m,.issue g.val p) ∉ es)
    (pending : UntilDispatch c.graph.loans g t.pc) :
    UntilDispatch c.graph.loans g s.pc ∧ s.handles g = t.handles g := by
  induction run with
  | nil => exact ⟨pending,rfl⟩
  | @cons src a e mid v tail dst u _ _ link rest ih =>
    obtain ⟨later,same⟩ := ih (fun m p mem => noIssue m p (List.mem_cons_of_mem _ mem)) pending
    cases link with
    | silent => exact ⟨later,same⟩
    | @step m event _ _ _ raw _ edge _ step =>
      have notDef : Risp.Loans.defines (c.graph.loans.event a.pc) g = false := by
        cases ev : c.graph.loans.event a.pc with
        | issue k p =>
          by_cases eq : k = g
          · subst k
            rw [ev] at raw
            exact False.elim (noIssue m p (by simp [← raw,rawEvent]))
          · simp [Risp.Loans.defines,eq]
        | _ => rfl
      obtain ⟨q,issued,_⟩ := (rest.checked.2.safe.pending pending).2.2
      exact ⟨.before edge notDef later,
        (kept_after_step step notDef (same.trans issued)).trans issued.symm⟩

/-- One accepted source region and one pair of checked tables must work
for *all* finite source paths, starting with no initialized leaves or loans. -/
def FunctionSafe (p : Risp.Core.Program) (f : Definition) : Prop :=
  ∃ c r entry b, verify p f = .ok c ∧ BodyPosition p f c r entry b ∧
    ∀ es dst, Advances [r] es dst → ∃ t, Run c b [r] (initial c) es dst t

theorem checked_function_safe (m : CheckedModule) (f : Definition) (mem : f ∈ m.source.image.defs) :
    FunctionSafe m.source.image.program f := by
  obtain ⟨c,good⟩ := every_body_verified m f mem
  obtain ⟨r,entry,b,pos⟩ := checked_body_positions good
  exact ⟨c,r,entry,b,good,pos,fun _ _ path => (start pos).follow pos.resolution path⟩

#print axioms checked_function_safe
#print axioms Ready.shared_overlap
#print axioms Ready.owner
#print axioms Ready.write
#print axioms Ready.pending
#print axioms Aligned.next
#print axioms Aligned.finished
#print axioms Run.split
#print axioms Run.pin
end Risp.Core.Graph.SoundPaths
