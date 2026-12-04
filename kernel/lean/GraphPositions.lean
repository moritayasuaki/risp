import CoreGraph

namespace Risp.Core.Graph.Positions
open Risp.Loans (Event)

abbrev Table := Array Point

structure Extension (before after : Table) : Prop where
  size : before.size ≤ after.size
  keeps : ∀ {i : Nat} {p : Point}, before[i]? = some p → after[i]? = some p

theorem Extension.refl (b : Table) : Extension b b := ⟨Nat.le_refl _,fun h => h⟩
theorem Extension.trans (a : Extension g h) (b : Extension h t) : Extension g t :=
  ⟨Nat.le_trans a.size b.size,fun old => b.keeps (a.keeps old)⟩
theorem Extension.push (b : Table) (p : Point) : Extension b (b.push p) := by
  refine ⟨by simp,?_⟩
  intro i old found
  have less := (Array.getElem?_eq_some_iff.mp found).choose
  simpa [Array.getElem?_push,Nat.ne_of_lt less] using found

def Backward (g : Table) : Prop :=
  ∀ {i : Nat} {p : Point}, g[i]? = some p → ∀ j ∈ p.successors, j < i

private theorem backward_push (older : Backward g) (point : Point)
    (refs : ∀ j ∈ point.successors, j < g.size) : Backward (g.push point) := by
  intro i p found j edge
  rw [Array.getElem?_push] at found
  split at found
  · rename_i same
    cases found; simpa [same] using refs j edge
  · exact older found j edge

/- A structural witness relates each operator occurrence to both its entry and
its *own* continuation in the final table, with the exact emitted event and all
successors. A sequence's intermediate position and every loop-free branch join
are shared graph positions. -/
mutual
inductive Located (g : Table) : Region → Nat → Nat → Prop where
  | empty : Located g .empty k k
  | action : g[i]? = some ⟨mem,access,[k]⟩ → Located g (.action mem access) i k
  | seq : Located g l i j → Located g r j k → Located g (.seq l r) i k
  | choice : g[i]? = some ⟨mem,access,es⟩ → LocatedArms g arms es k →
      Located g (.choice mem access arms) i k
inductive LocatedArms (g : Table) : Alternatives → List Nat → Nat → Prop where
  | last : Located g r e k → LocatedArms g (.last r) [e] k
  | more : Located g r e k → LocatedArms g rest es k → LocatedArms g (.more r rest) (e::es) k
end

mutual
theorem Located.extend (s : Located g r i k) (ext : Extension g h) : Located h r i k := by
  cases s with
  | empty => exact .empty
  | action site => exact .action (ext.keeps site)
  | seq left right => exact .seq (left.extend ext) (right.extend ext)
  | choice site arms => exact .choice (ext.keeps site) (arms.extend ext)
theorem LocatedArms.extend (s : LocatedArms g rs es k) (ext : Extension g h) : LocatedArms h rs es k := by
  cases s with
  | last body => exact .last (body.extend ext)
  | more body rest => exact .more (body.extend ext) (rest.extend ext)
end

structure Emission (r : Region) (k : Nat) (g : Table) (out : Nat × Table) : Prop where
  extension : Extension g out.2
  entry : out.1 < out.2.size
  ordered : Backward g → Backward out.2
  located : Located out.2 r out.1 k

structure ArmEmission (rs : Alternatives) (k : Nat) (g : Table) (out : List Nat × Table) : Prop where
  extension : Extension g out.2
  entries : ∀ i ∈ out.1, i < out.2.size
  ordered : Backward g → Backward out.2
  located : LocatedArms out.2 rs out.1 k

mutual
theorem emit_located (r : Region) (k : Nat) (g : Table) (prior : k < g.size) :
    Emission r k g (r.emit k g) := by
  cases r with
  | empty => exact ⟨.refl g,prior,id,.empty⟩
  | action mem access =>
    let pt : Point := ⟨mem,access,[k]⟩
    exact ⟨.push g pt,by simp [Region.emit],fun b => backward_push b _ (by simpa using prior),
      .action Array.getElem?_push_size⟩
  | seq l r =>
    obtain ⟨extR,rightOK,orderR,locR⟩ := emit_located r k g prior
    obtain ⟨extL,leftOK,orderL,locL⟩ := emit_located l _ _ rightOK
    exact ⟨extR.trans extL,leftOK,fun b => orderL (orderR b),.seq locL (locR.extend extL)⟩
  | choice mem access arms =>
    obtain ⟨ext,entries,order,loc⟩ := emit_arms_located arms k g prior
    let p : Point := ⟨mem,access,(arms.emit k g).1⟩
    let grow := Extension.push (arms.emit k g).2 p
    exact ⟨ext.trans grow,by simp [Region.emit],fun b => backward_push (order b) _ entries,
      .choice Array.getElem?_push_size (loc.extend grow)⟩
theorem emit_arms_located (arms : Alternatives) (k : Nat) (g : Table) (prior : k < g.size) :
    ArmEmission arms k g (arms.emit k g) := by
  cases arms with
  | last r =>
    obtain ⟨ext,entry,order,loc⟩ := emit_located r k g prior
    exact ⟨ext,by simpa [Alternatives.emit] using entry,order,.last loc⟩
  | more r rest =>
    obtain ⟨ea,iOK,orderA,locA⟩ := emit_located r k g prior
    obtain ⟨eb,esOK,orderB,locB⟩ := emit_arms_located rest k _ (Nat.lt_of_lt_of_le prior ea.size)
    refine ⟨ea.trans eb,?_,fun b => orderB (orderA b),.more (locA.extend eb) locB⟩
    intro j member
    rcases List.mem_cons.mp member with rfl | tail
    · exact Nat.lt_of_lt_of_le iOK eb.size
    · exact esOK _ tail
end

/-- Any successful compilation from a valid continuation preserves all
existing program positions and gives the original term a structural witness. -/
theorem term_positions {b : Builder}
    (source : (termRegion p env term).run ⟨b.leaves,b.loans⟩ = .ok (r,afterLabels))
    (valid : k < b.nodes.size) :
    let out := r.emit k b.nodes
    (compile p env term k).run b = .ok (out.1,⟨out.2,afterLabels.leaves,afterLabels.loans⟩) ∧
      Emission r k b.nodes out := by
  exact ⟨by simp [compile,StateT.run] at source ⊢; rw [source]; rfl,emit_located r k b.nodes valid⟩

def exitPoint : Point := ⟨.idle,.pass,[]⟩

private theorem exit_order : Backward #[exitPoint] := by
  intro i p h j mem
  have bound := (Array.getElem?_eq_some_iff.mp h).choose
  have eq : i = 0 := by simp at bound; omega
  subst i
  simp at h
  subst p
  contradiction

structure BodyPosition (p : Program) (f : Definition) (c : FlowProof) (reg : Region)
    (entry : Nat) (b : Builder) : Prop where
  source : ∃ labels, (functionRegion p f).run {} = .ok (reg,labels)
  generated : build p f = .ok (entry,b)
  resolution : Matches entry b c.graph
  located : Located b.nodes reg entry 0
  ordered : Backward b.nodes
  terminal : b.nodes[0]? = some exitPoint

/-- The proof is for the specific tables accepted by both data-flow passes. -/
theorem checked_body_positions (good : verify p f = .ok c) :
    ∃ reg entry b, BodyPosition p f c reg entry b := by
  have origin := verified_graph_origin good
  unfold tables at origin
  cases built : build p f with
  | error err => simp [built,bind,Except.bind] at origin
  | ok pair =>
    obtain ⟨entry,b⟩ := pair
    simp only [built,bind,Except.bind] at origin
    have matched := materialize_matches origin
    cases generated : (functionRegion p f).run {} with
    | error err => simp [build,generated,bind,Except.bind] at built
    | ok pair =>
      obtain ⟨reg,labels⟩ := pair
      have emitted := emit_located reg 0 #[exitPoint] (by decide)
      have eq : (reg.emit 0 #[exitPoint]).1 = entry ∧
          (⟨(reg.emit 0 #[exitPoint]).2,labels.leaves,labels.loans⟩ : Builder) = b := by
        simpa [build,generated,bind,Except.bind,pure,Except.pure,exitPoint] using built
      obtain ⟨rfl,rfl⟩ := eq
      exact ⟨reg,_,_,⟨⟨labels,generated⟩,built,matched,emitted.located,emitted.ordered exit_order,
        emitted.extension.keeps (by rfl : (#[exitPoint] : Array Point)[0]? = some exitPoint)⟩⟩

abbrev Label := Memory × Event Nat

/-- One lexical arm is selected without any constraint on branch outcomes. -/
inductive Selects : Alternatives → Region → Prop where
  | last : Selects (.last r) r
  | first : Selects (.more r rs) r
  | later : Selects rs r → Selects (.more a rs) r

/-- The control projection of a source function uses a stack of pending
regions. Sequence decomposition and empty regions have no observable event. -/
inductive Advance : List Region → Option Label → List Region → Prop where
  | empty : Advance (.empty :: rest) none rest
  | seq : Advance (.seq a b :: rest) none (a :: b :: rest)
  | action : Advance (.action m h :: rest) (some (m,h)) rest
  | choice : Selects arms r → Advance (.choice m h arms :: rest) (some (m,h)) (r :: rest)

inductive Cursor (g : Table) (k : Nat) : List Region → Nat → Prop where
  | done : Cursor g k [] k
  | push : Located g r i j → Cursor g k rest j → Cursor g k (r :: rest) i

inductive Link (g : Table) : Nat → Option Label → Nat → Prop where
  | silent : Link g i none i
  | step : g[i]? = some ⟨m,h,js⟩ → j ∈ js → Link g i (some (m,h)) j

theorem LocatedArms.select (pos : LocatedArms g arms entries k) (choose : Selects arms r) :
    ∃ j ∈ entries, Located g r j k := by
  induction choose generalizing entries with
  | last => cases pos with | last body => exact ⟨_,by simp,body⟩
  | first => cases pos with | more body rest => exact ⟨_,by simp,body⟩
  | later h ih =>
    cases pos with
    | more _ rest =>
      obtain ⟨j,mem,body⟩ := ih rest
      exact ⟨j,List.mem_cons_of_mem _ mem,body⟩

theorem cursor_step (atSource : Cursor g k source i) (move : Advance source event target) :
    ∃ j, Link g i event j ∧ Cursor g k target j := by
  cases move with
  | empty => cases atSource with | push pos rest => cases pos; exact ⟨_,.silent,rest⟩
  | seq =>
    cases atSource with
    | push pos rest => cases pos with | seq a b => exact ⟨_,.silent,.push a (.push b rest)⟩
  | action => cases atSource with | push pos rest => cases pos with | action here =>
                exact ⟨_,.step here (by simp),rest⟩
  | choice pick =>
    cases atSource with
    | push pos rest =>
      cases pos with
      | choice here arms =>
        obtain ⟨j,edge,body⟩ := arms.select pick
        exact ⟨j,.step here edge,.push body rest⟩

inductive Advances : List Region → List (Option Label) → List Region → Prop where
  | nil : Advances rest [] rest
  | cons : Advance a e b → Advances b es c → Advances a (e::es) c

inductive Walk (g : Table) : Nat → List (Option Label) → Nat → Prop where
  | nil : Walk g i [] i
  | cons : Link g i e j → Walk g j es k → Walk g i (e::es) k

theorem cursor_steps (pos : Cursor g k a i) (run : Advances a events b) :
    ∃ j, Walk g i events j ∧ Cursor g k b j := by
  induction run generalizing i with
  | nil => exact ⟨_,.nil,pos⟩
  | cons step _ ih =>
    obtain ⟨mid,edge,next⟩ := cursor_step pos step
    obtain ⟨j,path,final⟩ := ih next
    exact ⟨j,.cons edge path,final⟩

/-- Both abstract machines advance on the same finite index and the same edge. -/
structure AbstractState (c : FlowProof) where
  pc : Fin c.graph.nodes
  store : Risp.Flow.Store (Fin c.graph.leaves) Unit
  handles : Risp.Loans.Handles c.graph.handles

def initial (c : FlowProof) : AbstractState c := ⟨c.graph.memory.entry,fun _ => none,fun _ => none⟩

structure Reached (c : FlowProof) (s : AbstractState c) : Prop where
  memory : Risp.Flow.Reach (c.graph.memory.graph c.known) c.graph.memory.entry
    (initial c).store s.pc s.store
  loans : Risp.Loans.Reach c.graph.loans s.pc s.handles

inductive CheckedLink (c : FlowProof) : AbstractState c → Option Label → AbstractState c → Prop where
  | silent : CheckedLink c s none s
  | step : c.graph.memory.op s.pc = typedMemory c.graph.leaves m →
      rawEvent (c.graph.loans.event s.pc) = h →
      t.pc ∈ c.graph.memory.succ s.pc → t.pc ∈ c.graph.loans.succ s.pc →
      Risp.Flow.MemStep c.graph.memory.addr (c.graph.memory.op s.pc) s.store t.store →
      Risp.Loans.Step (c.graph.loans.event s.pc) s.handles t.handles →
      CheckedLink c s (some (m,h)) t

inductive CheckedWalk (c : FlowProof) : AbstractState c → List (Option Label) → AbstractState c → Prop where
  | nil : CheckedWalk c s [] s
  | cons : CheckedLink c s e t → CheckedWalk c t es u → CheckedWalk c s (e::es) u

theorem checked_link {c : FlowProof} (matched : Matches entry b c.graph)
    (init : Risp.Flow.Present (fun l => c.graph.memory.initialized l = true) (initial c).store)
    (edge : Link b.nodes i e j) (state : AbstractState c) (index : state.pc.val = i)
    (reached : Reached c state) :
    ∃ next, next.pc.val = j ∧ CheckedLink c state e next ∧ Reached c next := by
  cases edge with
  | silent => exact ⟨state,index,.silent,reached⟩
  | step raw mem =>
    obtain ⟨point,loc,edges,loanEvent,operation⟩ := matched.points state.pc
    rw [index,raw] at loc
    cases loc
    dsimp only at edges
    rw [← edges] at mem
    obtain ⟨dst,edge,idx⟩ := List.mem_map.mp mem
    have loanEdge : dst ∈ c.graph.loans.succ state.pc := matched.edges state.pc ▸ edge
    obtain ⟨store,move⟩ := (safe_memory_prefix c init reached.memory).2
    obtain ⟨handles,use⟩ := (safe_loan_prefix c reached.loans).2
    exact ⟨⟨dst,store,handles⟩,idx,.step operation loanEvent edge loanEdge move use,
      ⟨.next reached.memory edge move,.step reached.loans loanEdge use⟩⟩

private theorem checked_walk {c : FlowProof} (matched : Matches entry b c.graph)
    (init : Risp.Flow.Present (fun l => c.graph.memory.initialized l = true) (initial c).store)
    (walk : Walk b.nodes i es j) (s : AbstractState c) (index : s.pc.val = i)
    (reached : Reached c s) :
    ∃ next, next.pc.val = j ∧ CheckedWalk c s es next ∧ Reached c next := by
  induction walk generalizing s with
  | nil => exact ⟨s,index,.nil,reached⟩
  | cons e _ ih =>
    obtain ⟨mid,idx,link,safe⟩ := checked_link matched init e s index reached
    obtain ⟨last,idx,tail,safe⟩ := ih mid idx safe
    exact ⟨last,idx,.cons link tail,safe⟩

/-- Every finite source-control prefix of an accepted function runs through
the accepted memory and loan tables in lockstep, including each labelled
operation, and ends at the position of the remaining lexical continuation. -/
theorem verified_control_prefix (pos : BodyPosition p f c r entry b)
    (run : Advances [r] events remaining) :
    ∃ state, CheckedWalk c (initial c) events state ∧ Reached c state ∧
      Cursor b.nodes 0 remaining state.pc.val := by
  have init : Risp.Flow.Present (fun l => c.graph.memory.initialized l = true) (initial c).store := by
    intro l h
    have noneAtStart := pos.resolution.noInitialized l
    simp [noneAtStart] at h
  obtain ⟨j,walk,cur⟩ := cursor_steps (Cursor.push pos.located Cursor.done) run
  have start : Reached c (initial c) := ⟨.start,by
    show Risp.Loans.Reach c.graph.loans c.graph.memory.entry _
    rw [← pos.resolution.loanEntry]
    exact .start⟩
  obtain ⟨last,idx,checked,reached⟩ := checked_walk pos.resolution init walk (initial c)
    pos.resolution.memoryEntry start
  exact ⟨last,checked,reached,idx ▸ cur⟩

#print axioms checked_body_positions
#print axioms term_positions
#print axioms verified_control_prefix
end Risp.Core.Graph.Positions
