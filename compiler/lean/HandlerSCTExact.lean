import HandlerSCTDynamic
import HandlerSCTOptimal
import HandlerSCTPacked

/-!
Choose a shared order before testing each sweep for unsafe cycles.
The dynamic engine still builds the closure. A lazy certificate is
forced only at safety checks, then reused at the fixed point.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact

inductive Certificate where
  | blocks (s : Forest)
  | exact (s : Packed) (before rootCount work peak largest : Nat) (stats : Adaptive.Stats)

namespace Certificate

def Member : Certificate → Graph → Prop
  | .blocks s => s.Member
  | .exact s .. => s.Member

instance (c : Certificate) (g : Graph) : Decidable (c.Member g) := by
  cases c <;> unfold Member <;> infer_instance

def nodeCount : Certificate → Nat
  | .blocks s => s.cost
  | .exact s .. => s.table.nodeCount

def safe : Certificate → Bool
  | .blocks s => allSafe s.order s.table
  | .exact s .. => s.safe

end Certificate

def pack (s : Forest) : Certificate :=
  let a := search s.table
  .exact ⟨s.order,a.order,arrange s.table a.order⟩ s.cost
    (roots s.table).length a.work a.peak a.largest a.stats

/-- The limit selects a representation, never a partial permutation
search. With none, every safety check uses an exact minimizer. -/
def automaticLimit : Option Nat := some 8

def choose (limit : Option Nat) (s : Forest) : Certificate :=
  if limit.any (fun n => n < (variables s.table).length) then
    .blocks { s with table.manager := empty }
  else pack s

variable {s : Forest}

theorem choose_spec (limit : Option Nat) (h : s.Valid) :
    (choose limit s).safe = allSafe s.order s.table ∧
    (choose limit s).nodeCount ≤ s.cost ∧
    ∀ g, (choose limit s).Member g ↔ s.Member g := by
  unfold choose
  split
  · exact ⟨rfl,Nat.le_refl _,fun _ => .rfl⟩
  let p : Packed := ⟨s.order,(search s.table).order,arrange s.table (search s.table).order⟩
  have eq : ∀ k f, eval (p.table.root k) (pull 0 p.order f) = eval (s.table.root k) f :=
    arrange_eval (best h.reduced)
  exact ⟨Packed.safe_eq eq,(optimal h.reduced).2.2.2.1,Packed.member_iff eq⟩

/-- Store the query representation lazily. Extending a path only touches
the evolving dynamic forest. No speculative searches run between sweeps. -/
private structure State (limit : Option Nat) where
  source : Dynamic.State
  view : Thunk Certificate
  ready : view.get = choose limit source.forest

private def prepare (limit : Option Nat) (s : Dynamic.State) : State limit :=
  ⟨s, ⟨fun _ => choose limit s.forest⟩, rfl⟩

private def machine (limit : Option Nat) (cfg : Plan) : Engine (State limit) :=
  let e := Dynamic.machine cfg
  { ok := fun s => e.ok s.source
    mem := fun s => e.mem s.source
    empty := prepare limit e.empty
    extend := fun a s => prepare limit (e.extend a s.source)
    same := fun s t => e.same s.source t.source
    safe := fun s => s.view.get.safe
    init := e.init
    absent := e.absent
    step := fun a s => e.step a s.source
    step_iff := fun a s => e.step_iff a s.source
    same_iff := fun s t => e.same_iff s.source t.source
    safe_iff := by
      intro s h
      have good : s.source.forest.Valid := h
      rw [s.ready,(choose_spec limit good).1]
      exact e.safe_iff _ h }

def optimize (base : List Graph) (limit : Option Nat := automaticLimit) : Option Certificate :=
  let edges := generators base
  if edges.all Frontier.check then
    ((machine limit (plan edges)).solve edges).map (fun s => s.view.get)
  else none

theorem optimize_eq (base : List Graph) (limit : Option Nat) :
    (optimize base limit).isSome = (saturate base).all passes := by
  rw [← Dynamic.optimize_eq]
  simp only [optimize,Dynamic.optimize]
  split
  · rw [Option.isSome_map,Option.isSome_map,Engine.solve_eq,Engine.solve_eq]
  · rfl

variable {base : List Graph} {limit : Option Nat} {c : Certificate}

theorem origin (found : optimize base limit = some c) :
    ∃ f : Forest, f.Valid ∧ c = choose limit f ∧
      ∀ g, f.Member g ↔ g ∈ saturate (generators base) := by
  simp only [optimize, Option.ite_none_right_eq_some, Option.map_eq_some_iff] at found
  obtain ⟨_,t,h,rfl⟩ := found
  obtain ⟨ok,mem⟩ := (machine _ _).result h
  exact ⟨t.source.forest,ok,t.ready,mem⟩

theorem result (found : optimize base limit = some c) :
    ∀ g, c.Member g ↔ g ∈ saturate (generators base) := by
  obtain ⟨_,ok,rfl,mem⟩ := origin found
  exact fun g => ((choose_spec limit ok).2.2 g).trans (mem g)

/-- In uncapped mode the returned table itself is globally minimal for
the entire generator closure, with the reported original and final sizes. -/
def Minimum (base : List Graph) (c : Certificate) : Prop :=
    ∃ (f : Forest) (p : Packed) (work peak largest : Nat) (stats : Adaptive.Stats),
      f.Valid ∧ (∀ g, f.Member g ↔ g ∈ saturate (generators base)) ∧
      c = .exact p f.cost (roots f.table).length work peak largest stats ∧
      search f.table = ⟨⟨⟨p.order,p.table.nodeCount,work,peak⟩,largest⟩,stats⟩ ∧
      Adaptive.Bounds (search f.table) p.order.length (roots f.table).length f.cost ∧
      Independent.preprocess p.order.length (roots f.table) (variables f.table) ≤
        p.order.length * Independent.passBound (roots f.table).length p.order.length ∧
      Space.layerEntries 0 p.order (roots f.table) ≤
        (p.order.length+1) * ((roots f.table).length + f.cost) ∧
      p.layout = f.order ∧ p.order.Perm (variables f.table) ∧ Encodes f.table p.order p.table ∧
      p.table.nodeCount ≤ f.cost ∧
      ∀ ys, ys.Perm (variables f.table) → ∀ other, Encodes f.table ys other →
        p.table.nodeCount ≤ other.nodeCount

theorem minimum (found : optimize base none = some c) : Minimum base c := by
  obtain ⟨f,ok,rfl,mem⟩ := origin found
  obtain ⟨perm,enc,price,le,smallest⟩ := optimal ok.reduced
  have bounds := search_bound ok.reduced
  rw [← perm.length_eq] at bounds
  refine ⟨f,_,_,_,_,_,ok,mem,rfl,?_,bounds,?_,?_,rfl,perm,enc,le,smallest⟩
  · dsimp only
    rw [price]
  · dsimp only
    rw [perm.length_eq]
    exact Independent.preprocess_bound _ (live ok.reduced)
  · apply Nat.le_trans (Space.layer_entries_bound ..)
    rw [← measured (best ok.reduced)]
    exact Nat.mul_le_mul_left _ (Nat.add_le_add_left le _)

#print axioms choose_spec
#print axioms optimize_eq
#print axioms result
#print axioms minimum
end Risp.HandlerGroup.SizeChange.ROBDD.Exact
