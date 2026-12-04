import CoreReplay
import GroundLayout
import GraphPositions

namespace Risp.Machine.BranchSimulation
open Risp.Core (Ty Module Term)
open Risp.Core.Graph (Region Labels termRegion FlowProof Builder Matches typedMemory)
open Risp.Core.Graph.Positions
open Risp.OwnedStore (Shaped)
open Risp.Flow (MemStep)

inductive Guard where
  | literal (b : Bool)
  | owner (p : Risp.Core.Path)
  | branch (cond yes no : Guard)

def Guard.term : Guard → Term
  | .literal b => .node (.literal (.bool b)) (.value .bool) .nil
  | .owner p => .node (.owner p true) (.value .bool) .nil
  | .branch c y n => .node (.branch .bool) (.value .bool)
        (.cons c.term (.cons y.term (.cons n.term .nil)))

def Guard.region : Guard → Region
  | .literal _ => .empty
  | .owner p => .action (.read ⟨p.root,p.fields⟩) (.owner ⟨p.root,p.fields⟩ false)
  | .branch c y n => .seq c.region (.choice .idle .pass (.more y.region (.last n.region)))

theorem guard_region (e : Guard) (p : Risp.Core.Program) (env : Risp.Core.Graph.Handles) (lab : Labels) :
    (termRegion p env e.term).run lab = .ok (e.region,lab) := by
  induction e with
  | literal | owner => rfl
  | branch c y n ic iy ineg =>
    change ((do
      let l ← termRegion p env y.term
      let r ← termRegion p env n.term
      return Region.seq (← termRegion p env c.term) (.choice .idle .pass (.more l (.last r)))) :
      Risp.Core.Graph.Describe Region).run lab = _
    simp [StateT.run] at ic iy ineg
    simp [StateT.run,bind,StateT.bind,iy,ineg,ic,Except.bind,pure,StateT.pure,Except.pure,Guard.region]

def Guard.reads : Guard → List Risp.Core.Path
  | .literal _ => []
  | .owner p => [p]
  | .branch c y n => c.reads ++ y.reads ++ n.reads

/-- Physical bindings and ground layout for a closed guard. Initialization is
obtained from the accepted graph at the reached instruction. -/
def MemoryModel (c : FlowProof) (m : Module) (ctx : Context) (s : State)
    (a : AbstractState c) (q : Risp.Core.Path) : Prop :=
  ∃ root cell base, ctx.locals.lookup q.root = some (.owner root) ∧
    s.store.lookup root = some cell ∧ Shaped m.program.globals cell (base.subst ctx.substitution) ∧
    Risp.Core.select base q.fields = some .bool ∧ Layout.Represents c.graph.memory.addr a.store q.root base cell

private def start (s : State) (ctx : Context) (e : Guard) (tail : List Task) :=
  {s with work := .charge (.eval ctx e.term) :: tail}

private def result (s : State) (b : Bool) (tail : List Task) :=
  {s with operands := .value (.boolean b) :: s.operands, work := tail}

private theorem execute_read {q : Risp.Core.Path} (model : MemoryModel c m ctx s a q)
    (available : ∀ i, Risp.Flow.covers c.graph.memory.addr ⟨q.root,q.fields⟩ i = true →
      ∃ w, a.store i = some w) (tail : List Task) :
    ∃ b, Canonical.Path m (start s ctx (.owner q) tail) (result s b tail) := by
  obtain ⟨root,cell,base,binding,found,shape,selection,rep⟩ := model
  obtain ⟨_,v,path,read,vt⟩ := Layout.read_from_layout ctx.substitution rep shape selection available
  cases vt with
  | @boolean b =>
    let ready := {s with work := .eval ctx (Guard.owner q).term :: tail}
    have step : transition m ready = .ok (result s b tail) :=
      read_copy (s := ready) rfl binding found path read
    exact ⟨b,.next (t := ready) rfl (.next step .refl)⟩

private theorem join (left : Canonical.Path m s t) (right : Canonical.Path m t u) : Canonical.Path m s u := by
  induction left with
  | refl => exact right
  | next e rest ih => exact .next e (ih right)

private theorem checked_append (left : CheckedWalk c s es t) (right : CheckedWalk c t fs u) :
    CheckedWalk c s (es ++ fs) u := by
  induction left with
  | nil => exact right
  | cons edge _ ih => exact .cons edge (ih right)

private theorem mem_read (move : MemStep addr (.read dest) src dst) :
    dst = src ∧ (∀ i, Risp.Flow.covers addr dest i = true → ∃ w, src i = some w) := by
  cases move with | read available => exact ⟨rfl,available⟩

private theorem mem_idle (move : MemStep addr .idle src dst) : dst = src := by cases move; rfl

private theorem loan_read (h : Risp.Loans.Step (.owner dest false) src dst) : dst = src := by cases h; rfl
private theorem loan_idle (h : Risp.Loans.Step .pass src dst) : dst = src := by cases h; rfl

/-- Every event in this fragment leaves both abstract stores unchanged,
even when the graph routes the next instruction to a different address. -/
private theorem read_link {c : FlowProof} {s t : AbstractState c} (link : CheckedLink c s
    (some (.read dest,.owner dest false)) t) :
    t.store = s.store ∧ t.handles = s.handles ∧
    (∀ i, Risp.Flow.covers c.graph.memory.addr dest i = true → ∃ w, s.store i = some w) := by
  cases link with
  | step op ev _ _ move handles =>
    rw [op] at move
    obtain ⟨same,available⟩ := mem_read move
    cases evt : c.graph.loans.event s.pc <;> simp [Risp.Core.Graph.rawEvent,evt] at ev
    rename_i target unique
    obtain ⟨rfl,rfl⟩ := ev
    rw [evt] at handles
    exact ⟨same,loan_read handles,available⟩

private theorem choice_link {c : FlowProof} {s t : AbstractState c} (link : CheckedLink c s (some (.idle,.pass)) t) :
    t.store = s.store ∧ t.handles = s.handles := by
  cases link with
  | step op ev _ _ move handles =>
    rw [op] at move
    have same := mem_idle move
    cases evt : c.graph.loans.event s.pc <;> simp [Risp.Core.Graph.rawEvent,evt] at ev
    rw [evt] at handles
    exact ⟨same,loan_idle handles⟩

private theorem blank_start {c : FlowProof} (mat : Matches entry b c.graph) :
    Risp.Flow.Present (fun i => c.graph.memory.initialized i = true) (Risp.Core.Graph.Positions.initial c).store := by
  intro l h
  simp [mat.noInitialized l] at h

/-- An arbitrary nest of conditional guards follows the checked graph selected
by the *actual* Boolean operands of the CEK machine. The continuation and
operand tail are arbitrary. Graph initialization supplies every projected read. -/
theorem execute (e : Guard) {c : FlowProof} (mat : Matches entry b c.graph) (ctx : Context)
    (s : State) (a : AbstractState c) (here : a.pc.val = i) (reached : Reached c a)
    (pos : Located b.nodes e.region i k) (models : ∀ q ∈ e.reads, MemoryModel c m ctx s a q)
    (tail : List Task) :
    ∃ value next events, Canonical.Path m (start s ctx e tail) (result s value tail) ∧
      CheckedWalk c a events next ∧ Reached c next ∧ next.pc.val = k ∧
      next.store = a.store ∧ next.handles = a.handles := by
  induction e generalizing i k a tail with
  | literal v =>
    cases pos
    exact ⟨v,a,[],.next (t := {s with work := .eval ctx (Guard.literal v).term :: tail}) rfl
      (.next rfl .refl),.nil,reached,here,rfl,rfl⟩
  | owner q =>
    cases pos with
    | action site =>
      obtain ⟨next,npc,step,reached'⟩ := checked_link mat (blank_start mat)
        (Link.step site (by simp) : Link b.nodes i _ k) a here reached
      obtain ⟨store,handles,avail⟩ := read_link step
      obtain ⟨v,ran⟩ := execute_read (models q (by simp [Guard.reads])) avail tail
      exact ⟨v,next,_,ran,.cons step .nil,reached',npc,store,handles⟩
  | branch cond yes no ic iy ineg =>
    cases pos with
    | seq condPos choosePos =>
      let frame := Task.choose ctx yes.term no.term
      obtain ⟨v,atBranch,ces,ranC,walkC,reachC,pcC,storeC,handlesC⟩ :=
        ic a here reached condPos (fun q h => models q (by simp [Guard.reads,h])) (frame :: tail)
      cases choosePos with
      | choice site arms =>
        have runArm (arm : Guard)
            (selected : arm = (if v then yes else no))
            (pick : Selects (.more yes.region (.last no.region)) arm.region)
            (sub : ∀ q ∈ arm.reads, q ∈ (Guard.branch cond yes no).reads)
            (ih : ∀ {u j} (a' : AbstractState c), a'.pc.val = u → Reached c a' →
              Located b.nodes arm.region u j →
              (∀ q ∈ arm.reads, MemoryModel c m ctx s a' q) → ∀ pending : List Task,
              ∃ value next events, Canonical.Path m (start s ctx arm pending) (result s value pending) ∧
                CheckedWalk c a' events next ∧ Reached c next ∧ next.pc.val = j ∧
                next.store = a'.store ∧ next.handles = a'.handles) :
            ∃ value next events, Canonical.Path m (start s ctx (.branch cond yes no) tail) (result s value tail) ∧
              CheckedWalk c a events next ∧ Reached c next ∧ next.pc.val = k ∧
              next.store = a.store ∧ next.handles = a.handles := by
          obtain ⟨target,edge,armPos⟩ := arms.select pick
          obtain ⟨before,npc,hop,reachedArm⟩ := checked_link mat (blank_start mat) (.step site edge) atBranch pcC reachC
          obtain ⟨storeB,handlesB⟩ := choice_link hop
          have modelB : ∀ q ∈ arm.reads, MemoryModel c m ctx s before q := by
            intro q h
            have known := models q (sub q h)
            simpa only [MemoryModel,storeB,storeC] using known
          obtain ⟨ans,after,aes,ranA,walkA,reachA,pcA,storeA,handlesA⟩ := ih before npc reachedArm armPos modelB tail
          have resume : transition m (result s v (frame::tail)) = .ok (start s ctx arm tail) := by
            subst arm; cases v <;> rfl
          let branch := Guard.branch cond yes no
          have route : Canonical.Path m (start s ctx branch tail) (start s ctx cond (frame::tail)) :=
            .next (t := {s with work := .eval ctx branch.term :: tail}) rfl (.next rfl .refl)
          exact ⟨ans,after,_,join route (join ranC (.next resume ranA)),checked_append walkC (.cons hop walkA),
            reachA,pcA,storeA.trans (storeB.trans storeC),handlesA.trans (handlesB.trans handlesC)⟩
        cases v with
        | true => exact runArm yes rfl .first (fun q h => by simp [Guard.reads,h]) (fun a h => iy a h)
        | false => exact runArm no rfl (.later .last) (fun q h => by simp [Guard.reads,h]) (fun a h => ineg a h)

#print axioms guard_region
#print axioms execute
end Risp.Machine.BranchSimulation
