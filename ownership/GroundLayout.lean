import MachineFrames

namespace Risp.Machine.Layout
open Risp.Core (Ty Subst select)
open Risp.Flow (Place MemStep covers)
open Risp.OwnedStore (Cell atPath unpack leafPaths FullyPresent Shaped)
open Risp.Core.Graph (layout)

/-- Substitution can expand an abstract type variable into a pair tree. Field
projections already resolved at definition time still select the same component. -/
theorem select_subst (s : Subst) (selected : select t path = some u) :
    select (t.subst s) path = some (u.subst s) := by
  induction path generalizing t with
  | nil => simp [select] at selected; cases selected; rfl
  | cons b path ih =>
    cases t <;> try contradiction
    rename_i l r
    cases b <;> exact ih selected

private theorem nonempty_leaf (t : Ty) : ∃ p, p ∈ leafPaths t := by
  cases t with
  | pair a b =>
    obtain ⟨p,mem⟩ := nonempty_leaf a
    exact ⟨false::p,List.mem_append_left _ (List.mem_map.mpr ⟨p,mem,rfl⟩)⟩
  | _ => exact ⟨[],by simp [leafPaths]⟩
termination_by sizeOf t

theorem layout_fields (t : Ty) (p : Place) :
    layout p t = (leafPaths t).map (fun fields => (⟨p.root,p.fields ++ fields⟩ : Place)) := by
  cases t with
  | pair a b =>
    rw [layout,layout_fields a,layout_fields b]
    simp [leafPaths,List.map_append,List.map_map,Function.comp_def,List.append_assoc]
  | _ => simp [layout,leafPaths]
termination_by sizeOf t

/-- Every concrete leaf of a ground instantiation belongs to the subtree
represented by a static leaf. In particular a type variable represents its
entire value irrespective of the number of pair fields in its instantiation. -/
theorem ground_coverage (t : Ty) (s : Subst) (mem : q ∈ leafPaths (t.subst s)) :
    ∃ p ∈ leafPaths t, p <+: q := by
  cases t with
  | pair l r =>
    simp only [Ty.subst,leafPaths,List.mem_append,List.mem_map] at mem
    rcases mem with ⟨v,member,rfl⟩ | ⟨v,member,rfl⟩
    · obtain ⟨p,inside,w,eq⟩ := ground_coverage l s member
      exact ⟨false::p,List.mem_append_left _ (List.mem_map.mpr ⟨p,inside,rfl⟩),w,congrArg (false::·) eq⟩
    · obtain ⟨p,inside,w,eq⟩ := ground_coverage r s member
      exact ⟨true::p,List.mem_append_right _ (List.mem_map.mpr ⟨p,inside,rfl⟩),w,congrArg (true::·) eq⟩
  | _ => exact ⟨[],by simp [leafPaths],List.nil_prefix⟩
termination_by sizeOf t

private theorem static_under (sel : select t p = some u) (h : q ∈ leafPaths u) :
    p ++ q ∈ leafPaths t := by
  induction p generalizing t with
  | nil => simp [select] at sel; cases sel; exact h
  | cons side p ih =>
    cases t <;> try contradiction
    cases side with
    | false => exact List.mem_append_left _ (List.mem_map.mpr ⟨p++q,ih sel,rfl⟩)
    | true => exact List.mem_append_right _ (List.mem_map.mpr ⟨p++q,ih sel,rfl⟩)

private theorem static_root_read (t : Ty) (s : Subst) (c : Cell) (shape : Shaped g c (t.subst s))
    (ready : ∀ q ∈ leafPaths t, ((atPath c q).bind unpack).isSome) : ∃ v, unpack c = some v := by
  cases t with
  | pair l r =>
    cases shape with
    | hole =>
      obtain ⟨p,mem⟩ := nonempty_leaf l
      have no := ready (false::p) (List.mem_append_left _ (List.mem_map.mpr ⟨p,mem,rfl⟩))
      simp [atPath] at no
    | value _ nonPair => contradiction
    | pair sl sr =>
      obtain ⟨a,ha⟩ := static_root_read l s _ sl (by
        intro p mem; exact ready (false::p) (List.mem_append_left _ (List.mem_map.mpr ⟨p,mem,rfl⟩)))
      obtain ⟨b,hb⟩ := static_root_read r s _ sr (by
        intro p mem; exact ready (true::p) (List.mem_append_right _ (List.mem_map.mpr ⟨p,mem,rfl⟩)))
      exact ⟨.pair a b,by simp [unpack,ha,hb]⟩
  | _ => exact Option.isSome_iff_exists.mp (by simpa [atPath] using ready [] (by simp [leafPaths]))
termination_by sizeOf t

/-- The abstract initialization store maps each definition-time field to the
physical slot selected in a concrete activation. Other roots are unrestricted. -/
structure Represents {n : Nat} (addrs : Fin n → Place) (abstract : Risp.Flow.Store (Fin n) Unit)
    (root : Nat) (t : Ty) (c : Cell) : Prop where
  enumerated : ∀ loc ∈ layout ⟨root,[]⟩ t, ∃ i, addrs i = loc
  faithful : ∀ i, (addrs i).root = root → abstract i = some () →
    ((atPath c (addrs i).fields).bind unpack).isSome

private theorem selected_cell (shape : Shaped g c t) (selected : select t p = some u)
    (hp : atPath c p = some a) : Shaped g a u := by
  induction p generalizing c t with
  | nil => simp [atPath] at hp; simp [select] at selected; subst_vars; exact shape
  | cons side tail ih =>
    cases shape with
    | hole | value => simp [atPath] at hp
    | pair hl hr => cases side <;> exact ih (by assumption) selected hp

/-- Initialization of all *static* leaf indices covered by the current projected
access suffices to read a typed *ground* value in the real storage. -/
theorem read_from_layout (sub : Subst) (rel : Represents addrs abstract root t c)
    (shape : Shaped globals c (t.subst sub)) (sel : select t fields = some ty)
    (available : ∀ i, covers addrs ⟨root,fields⟩ i = true → ∃ w, abstract i = some w) :
    ∃ slot v, atPath c fields = some slot ∧ unpack slot = some v ∧
      Risp.CallMachine.Typed globals v (ty.subst sub) := by
  have allStatic : ∀ q ∈ leafPaths ty, ((atPath c (fields++q)).bind unpack).isSome := by
    intro q inside
    have mem := static_under sel inside
    have member : (⟨root,fields++q⟩ : Place) ∈ layout ⟨root,[]⟩ t := by
      rw [layout_fields]
      exact List.mem_map.mpr ⟨fields++q,mem,rfl⟩
    obtain ⟨i,hi⟩ := rel.enumerated _ member
    have coversLeaf : covers addrs ⟨root,fields⟩ i = true := by simp [covers,hi]
    obtain ⟨⟨⟩,got⟩ := available i coversLeaf
    simpa [hi] using rel.faithful i (by simp [hi]) got
  cases placeEq : atPath c fields with
  | none =>
    obtain ⟨q,inside⟩ := nonempty_leaf ty
    have impossible := allStatic q inside
    simp [Risp.OwnedStore.atPath_append,placeEq] at impossible
  | some slot =>
    have localShape := selected_cell shape (select_subst sub sel) placeEq
    obtain ⟨v,read⟩ := static_root_read ty sub slot localShape (by
      intro q inside
      simpa [Risp.OwnedStore.atPath_append,placeEq] using allStatic q inside)
    exact ⟨slot,v,rfl,read,Risp.OwnedStore.unpack_typed localShape read⟩


private theorem complete_of_read (shape : Shaped g c t) (read : (unpack c).isSome) : FullyPresent c [] t := by
  induction shape with
  | hole => contradiction
  | @value v t tp atom =>
    cases t <;> simp_all [Risp.OwnedStore.pairTy,FullyPresent,leafPaths,atPath,unpack]
  | @pair l a r b sl sr ihl ihr =>
    cases hl : unpack l <;> cases hr : unpack r <;> try simp [unpack,hl,hr] at read
    intro p mem
    simp only [leafPaths,List.mem_append,List.mem_map] at mem
    rcases mem with ⟨q,h,rfl⟩ | ⟨q,h,rfl⟩
    · exact ihl (by simp [hl]) q h
    · exact ihr (by simp [hr]) q h

/-- The compiler of an owner-access term emits exactly the event consumed by
the static memory and loan analyses, pointing to the supplied continuation. -/
theorem compile_owner_point (program : Risp.Core.Program) (env : Risp.Core.Graph.Handles)
    (p : Risp.Core.Path) (copy : Bool) (ty : Risp.Core.OperandType) (k : Nat) (b : Risp.Core.Graph.Builder) :
    (Risp.Core.Graph.compile program env (.node (.owner p copy) ty .nil) k).run b =
      .ok (b.nodes.size,{b with nodes := b.nodes.push ⟨if copy then .read ⟨p.root,p.fields⟩ else .move ⟨p.root,p.fields⟩,
         .owner ⟨p.root,p.fields⟩ (!copy),[k]⟩}) := rfl

/-- Couple an actual owned read or move to the reached program point. The graph
supplies the initialization premise for the projected runtime value even when a
generic was instantiated with a nested pair. -/
theorem checked_owner_step {cert : Risp.Core.Graph.FlowProof} {n : Fin cert.graph.nodes}
    {start abstract : Risp.Flow.Store (Fin cert.graph.leaves) Unit} {p : Risp.Core.Path} {cp : Bool}
    (entry : Risp.Flow.Present (fun i => cert.graph.memory.initialized i = true) start)
    (reach : Risp.Flow.Reach (cert.graph.memory.graph cert.known) cert.graph.memory.entry start n abstract)
    (event : cert.graph.memory.op n =
      if cp then .read ⟨p.root,p.fields⟩ else .move ⟨p.root,p.fields⟩)
    (work : s.work = .eval ctx (.node (.owner p cp) written .nil) :: tail)
    (binding : ctx.locals.lookup p.root = some (.owner runtimeRoot))
    (found : s.store.lookup runtimeRoot = some c)
    (rel : Represents cert.graph.memory.addr abstract p.root base c)
    (shape : Shaped m.program.globals c (base.subst ctx.substitution))
    (sel : select base p.fields = some ty)
    (annot : cp = ty.copyable bounds)
    (actuals : ∀ x, bounds.lookup x = some true →
      Risp.Core.Copy [] ((ctx.substitution.lookup x).getD (.var x)))
    (account : Accounted s) (roots : RootsOK s) :
    ∃ u v, transition m s = .ok u ∧ Risp.CallMachine.Typed m.program.globals v (ty.subst ctx.substitution) ∧
      Accounted u ∧ u.operands = .value v :: s.operands ∧
      (cp = true → u.store = s.store) ∧
      (cp = false → ∃ out, u.store.lookup runtimeRoot = some out ∧
        Shaped m.program.globals out (base.subst ctx.substitution) ∧ atPath out p.fields = some .hole) := by
  obtain ⟨_,can⟩ := (Risp.Core.Graph.safe_memory_prefix cert entry reach).2
  rw [event] at can
  have readable : ∀ i, covers cert.graph.memory.addr ⟨p.root,p.fields⟩ i = true → ∃ w, abstract i = some w := by
    cases cp <;> simp at can <;> cases can <;> assumption
  obtain ⟨slot,v,path,read,_⟩ := read_from_layout ctx.substitution rel shape sel readable
  have selectedTy := select_subst ctx.substitution sel
  have full := complete_of_read (selected_cell shape selectedTy path) (by simp [read])
  apply machine_owner_safe account roots.1 work binding found shape selectedTy _ (ground_copy_permission annot actuals)
  intro suffix leaf
  simpa [Risp.OwnedStore.atPath_append,path] using full suffix leaf

/-- A statically legal projection cannot descend strictly below an abstract
leaf. This includes a type variable whose ground instantiation is a pair. -/
theorem leaf_cannot_be_parent (selected : select t path = some u)
    (leaf : q ∈ leafPaths t) (parent : q <+: path) : path = q := by
  induction path generalizing t q with
  | nil => simp at parent; exact parent.symm
  | cons side rest ih =>
    cases t <;> try contradiction
    simp only [leafPaths,List.mem_append,List.mem_map] at leaf
    rcases leaf with ⟨p,mem,rfl⟩ | ⟨p,mem,rfl⟩
    · simp only [List.cons_prefix_cons] at parent
      rcases parent with ⟨rfl,shorter⟩
      exact congrArg (false::·) (ih selected mem shorter)
    · simp only [List.cons_prefix_cons] at parent
      rcases parent with ⟨rfl,shorter⟩
      exact congrArg (true::·) (ih selected mem shorter)

/-- A concrete partial move simulates the abstract move of every covered leaf.
Uncovered tracked fields retain their actual payloads. The restriction on the
root's leaf indices is exactly what the distinct-binder check makes possible. -/
theorem move_preserves_layout (rel : Represents addrs abstract root base c)
    (ownLeaves : ∀ i, (addrs i).root = root → (addrs i).fields ∈ leafPaths base)
    (selected : select base p = some ty)
    (moved : Risp.OwnedStore.replace c .hole p = some (out,old)) :
    Represents addrs (fun i => if covers addrs ⟨root,p⟩ i then none else abstract i) root base out := by
  refine ⟨rel.enumerated,?_⟩
  intro i same init
  by_cases covered : covers addrs ⟨root,p⟩ i = true
  · simp [covered] at init
  · have apart : ¬ (p <+: (addrs i).fields ∨ (addrs i).fields <+: p) := by
      intro clash
      have first : p <+: (addrs i).fields := by
        rcases clash with before | after
        · exact before
        · simp [leaf_cannot_be_parent selected (ownLeaves i same) after]
      exact covered (by simp [covers,same,List.isPrefixOf_iff_prefix,first])
    rw [Risp.Machine.unrelated_path moved apart]
    exact rel.faithful i same (by simpa [covered] using init)

private theorem leaf_type (mem : q ∈ leafPaths t) : ∃ ty, select t q = some ty := by
  cases t with
  | pair l r =>
    rcases List.mem_append.mp mem with left | right
    · obtain ⟨p,inside,rfl⟩ := List.mem_map.mp left
      exact leaf_type (t := l) inside
    · obtain ⟨p,inside,rfl⟩ := List.mem_map.mp right
      exact leaf_type (t := r) inside
  | _ => simp [leafPaths] at mem; subst q; exact ⟨_,rfl⟩
termination_by sizeOf t

private theorem subtree_leaf (sel : select t path = some u) (mem : path ++ q ∈ leafPaths t) :
    q ∈ leafPaths u := by
  induction path generalizing t with
  | nil => simp [select] at sel; cases sel; exact mem
  | cons dir xs ih =>
    cases t <;> try contradiction
    cases dir <;> simp [leafPaths] at mem <;> exact ih sel mem

private theorem packed_field (typed : Risp.CallMachine.Typed g v t) (sel : select t p = some u) :
    ∃ field, atPath (Risp.OwnedStore.pack v) p = some (Risp.OwnedStore.pack field) ∧
      Risp.CallMachine.Typed g field u := by
  induction p generalizing t v with
  | nil => simp [select] at sel; cases sel; exact ⟨_,rfl,typed⟩
  | cons dir p ih =>
    cases typed <;> try contradiction
    rename_i left right
    cases dir <;> exact ih (by assumption) sel

/-- Whole-root assignment establishes every static leaf from the incoming
ground payload, including previously missing fields. -/
theorem assign_preserves_layout (rel : Represents addrs abstract root base c)
    (ownLeaves : ∀ i, (addrs i).root = root → (addrs i).fields ∈ leafPaths base)
    (typed : Risp.CallMachine.Typed globals rhs (base.subst sub)) :
    Represents addrs (fun i => if (addrs i).root = root then some () else abstract i)
      root base (Risp.OwnedStore.pack rhs) := by
  refine ⟨rel.enumerated,?_⟩
  intro i same _
  obtain ⟨_,leaf⟩ := leaf_type (ownLeaves i same)
  obtain ⟨v,found,_⟩ := packed_field typed (select_subst sub leaf)
  simp [found,Risp.OwnedStore.unpack_pack]

/-- The abstract replacement sets the selected leaves and preserves all
others. The concrete exchange installs a complete typed field in the same
position and transfers its old payload to the cleanup queue. -/
theorem replace_preserves_layout (rel : Represents addrs abstract root base c)
    (ownLeaves : ∀ i, (addrs i).root = root → (addrs i).fields ∈ leafPaths base)
    (sel : select base p = some ty) (typed : Risp.CallMachine.Typed globals rhs (ty.subst sub))
    (installed : Risp.OwnedStore.replace c (Risp.OwnedStore.pack rhs) p = some (out,old)) :
    Represents addrs (fun i => if covers addrs ⟨root,p⟩ i then some () else abstract i) root base out := by
  refine ⟨rel.enumerated,?_⟩
  intro i same init
  have member := ownLeaves i same
  by_cases covered : covers addrs ⟨root,p⟩ i = true
  · obtain ⟨q,eq⟩ : p <+: (addrs i).fields := by
      simpa [covers,same,List.isPrefixOf_iff_prefix] using covered
    rw [←eq] at member ⊢
    obtain ⟨_,leaf⟩ := leaf_type (subtree_leaf sel member)
    obtain ⟨v,found,_⟩ := packed_field typed (select_subst sub leaf)
    simp [Risp.OwnedStore.atPath_append,(Risp.OwnedStore.replaced_path installed).2,found,Risp.OwnedStore.unpack_pack]
  · have apart : ¬ (p <+: (addrs i).fields ∨ (addrs i).fields <+: p) := by
      intro clash
      have prefixOf : p <+: (addrs i).fields := by
        rcases clash with before | after
        · exact before
        · simp [leaf_cannot_be_parent sel member after]
      exact covered (by simp [covers,same,List.isPrefixOf_iff_prefix,prefixOf])
    rw [Risp.Machine.unrelated_path installed apart]
    exact rel.faithful i same (by simpa [covered] using init)

#print axioms assign_preserves_layout
#print axioms replace_preserves_layout
#print axioms move_preserves_layout
#print axioms ground_coverage
#print axioms compile_owner_point
#print axioms read_from_layout
#print axioms checked_owner_step
end Risp.Machine.Layout
