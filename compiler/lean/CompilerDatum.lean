import CompilerProof

namespace Risp.Compiler
open Risp.Core (Term Module node)
open Risp.Machine (State Context Operand Task)
open Risp.Machine.Canonical (Path)
open Risp.Stdlib (Datum)
open Risp.Host (HostDatum)

/-- The ownership-producing expression grammar of the Rust backend. A cons
moves each newly constructed child into its own Box. -/
inductive RustDatum where
  | nil
  | quoted (d : HostDatum) (valid : d.valid = true)
  | boolean (v : Rust .bit)
  | word (v : Rust .word)
  | symbol (v : Rust .symbol)
  | cons (head tail : RustDatum)

private def quoteRust : HostDatum → String
  | .nil => "Dat::Nil"
  | .boolean b => "Dat::Bool(" ++ toString b ++ ")"
  | .word n => s!"Dat::Num({n}u32)"
  | .symbol s => "Dat::Sym(Sym(\"" ++ s ++ "\"))"
  | .cons a b => "make_cons(" ++ quoteRust a ++ ", " ++ quoteRust b ++ ")"

def RustDatum.render (name : Nat → Nat) : RustDatum → String
  | .nil => "Dat::Nil"
  | .quoted d _ => quoteRust d
  | .boolean v => "Dat::Bool(" ++ v.render name ++ ")"
  | .word v => "Dat::Num(" ++ v.render name ++ ")"
  | .symbol v => "Dat::Sym(" ++ v.render name ++ ")"
  | .cons l r => "make_cons(" ++ l.render name ++ ", " ++ r.render name ++ ")"

def RustDatum.eval (vars : Valuation) : RustDatum → HostDatum
  | .nil => .nil
  | .quoted d _ => d
  | .boolean v => .boolean (v.eval vars)
  | .word v => .word (v.eval vars)
  | .symbol v => .symbol (v.eval vars)
  | .cons l r => .cons (l.eval vars) (r.eval vars)

def RustDatum.core : RustDatum → Term
  | .nil => node (.literal (.quoted .nil)) (.value .datum) []
  | .quoted d _ => node (.literal (.quoted d)) (.value .datum) []
  | .boolean v => node (.prim .toBoolDatum) (.value .datum) [v.core]
  | .word v => node (.prim .toNumDatum) (.value .datum) [v.core]
  | .symbol v => node (.prim .toSymDatum) (.value .datum) [v.core]
  | .cons a b => node (.prim .cons) (.value .datum) [a.core,b.core]

def RustDatum.nodes : RustDatum → Nat
  | .quoted d _ => d.size
  | .cons l r => l.nodes + r.nodes + 1
  | _ => 1

/-- Allocate ghost identities in source evaluation order: both children
complete before the cons root is allocated. -/
def RustDatum.allocate (vars : Valuation) (start : Nat) : RustDatum → Datum
  | .nil => .nil start
  | .quoted d _ => Risp.Host.decorate start d
  | .boolean v => .bool start (v.eval vars)
  | .word v => .num start (v.eval vars)
  | .symbol v => .sym start (v.eval vars)
  | .cons l r => .cons (start+l.nodes+r.nodes) (l.allocate vars start) (r.allocate vars (start+l.nodes))

theorem allocation_erases (e : RustDatum) (vars : Valuation) (start : Nat) :
    Risp.Host.eraseDatum (e.allocate vars start) = e.eval vars := by
  have literal (d : HostDatum) (k : Nat) : Risp.Host.eraseDatum (Risp.Host.decorate k d) = d := by
    induction d generalizing k <;> simp_all [Risp.Host.decorate,Risp.Host.eraseDatum]
  induction e generalizing start <;> simp_all [RustDatum.allocate,RustDatum.eval,Risp.Host.eraseDatum]

def RustDatum.ready (ctx : Context) (s : State) (vars : Valuation) : RustDatum → Prop
  | .nil | .quoted .. => True
  | .boolean v | .word v | .symbol v => v.ready ctx s vars
  | .cons a b => a.ready ctx s vars ∧ b.ready ctx s vars

private theorem scalar_store (v : Rust k) (same : s.store = t.store) :
    v.ready ctx s vars ↔ v.ready ctx t vars := by
  induction v <;> simp_all [Rust.ready]

private theorem ready_store (e : RustDatum) (same : s.store = t.store) :
    e.ready ctx s vars ↔ e.ready ctx t vars := by
  induction e <;> simp_all [RustDatum.ready,scalar_store _ same]

private def frame (s : State) (work : List Task) (args : List Operand) :=
  {s with work := work, operands := args}

private theorem chain (a : Path m s t) (b : Path m t u) : Path m s u := by
  induction a with
  | refl => exact b
  | next e _ ih => exact .next e (ih b)

/-- Evaluation of every constructor tree produces exactly its fresh node
identities and advances no counter except nextToken. All existing roots and
the whole caller continuation survive. -/
theorem datum_simulation (m : Module) (ctx : Context) (s : State) (vars : Valuation)
    (e : RustDatum) (ok : e.ready ctx s vars) (tail : List Task) (args : List Operand) :
    Path m (frame s (.eval ctx e.core :: tail) args)
      (frame {s with nextToken := s.nextToken+e.nodes} tail
        (.value (.datum (e.allocate vars s.nextToken)) :: args)) := by
  induction e generalizing s tail args with
  | nil | quoted => exact .next rfl .refl
  | boolean v | word v | symbol v =>
    exact .next rfl (.next rfl (chain (expression_simulation m ctx s vars v ok _ _) (.next rfl .refl)))
  | cons l r il ir =>
    let afterLeft := {s with nextToken := s.nextToken+l.nodes}
    have right : r.ready ctx afterLeft vars := (ready_store r (s:=s) (t:=afterLeft) rfl).mp ok.2
    have endClock : s.nextToken+(RustDatum.cons l r).nodes = afterLeft.nextToken+r.nodes+1 := by
      simp [RustDatum.nodes,afterLeft,Nat.add_assoc]
    rw [endClock]
    exact .next rfl (.next rfl (chain (il s ok.1 _ _) (.next rfl (chain (ir afterLeft right _ _) (.next rfl .refl)))))

private def recoverDatum : Nat → Term → Option RustDatum
  | 0,_ => none
  | n+1,.node op _ children => do
    match op,Risp.Machine.termsOf children with
    | .literal (.quoted d),[] => if h : d.valid then return .quoted d h else none
    | .prim .toBoolDatum,[v] => return .boolean (← requireType .bit (← reconstruct n v))
    | .prim .toNumDatum,[v] => return .word (← requireType .word (← reconstruct n v))
    | .prim .toSymDatum,[v] => return .symbol (← requireType .symbol (← reconstruct n v))
    | .prim .cons,[a,b] => return .cons (← recoverDatum n a) (← recoverDatum n b)
    | _,_ => none

def RustDatum.uses : RustDatum → List (Nat × Scalar)
  | .nil | .quoted .. => []
  | .boolean v | .word v | .symbol v => v.uses
  | .cons a b => a.uses ++ b.uses

theorem allocation_size (e : RustDatum) (vals : Valuation) : (e.eval vals).size = e.nodes := by
  induction e <;> simp_all [RustDatum.eval,RustDatum.nodes,Risp.Host.HostDatum.size] <;> omega

/-- Each identity in the fresh allocation interval occurs exactly once in
the returned tree. Opaque quotes allocate preorder, ordinary cons postorder. -/
theorem allocation_range (e : RustDatum) (vals : Valuation) (start token : Nat) :
    Risp.Cleanup.count token (Risp.OwnedStore.datumTree (e.allocate vals start)) =
      Risp.Host.interval token start e.nodes := by
  induction e generalizing start with
  | quoted d valid => exact Risp.Host.decorate_range d start token
  | cons l r il ir =>
    simp only [RustDatum.allocate,RustDatum.nodes,Risp.OwnedStore.datumTree,Risp.Cleanup.count,il,ir]
    unfold Risp.Cleanup.occurrence Risp.Host.interval
    split <;> split <;> split <;> split <;> omega
  | nil | boolean | word | symbol =>
    simp only [RustDatum.allocate,RustDatum.nodes,Risp.OwnedStore.datumTree,Risp.Cleanup.count]
    unfold Risp.Cleanup.occurrence Risp.Host.interval
    split <;> split <;> omega

structure OwnedBody (d : Risp.Core.Definition) where
  tree : RustDatum
  source : tree.core = d.body
  distinct : (d.sig.params.map Risp.Core.Formal.id).Nodup
  bound : tree.uses.all (aligned d) = true

def constructorBody (d : Risp.Core.Definition) : Option (OwnedBody d) := do
  let e ← recoverDatum (height d.body) d.body
  if h : e.core = d.body ∧ (d.sig.params.map Risp.Core.Formal.id).Nodup ∧
      e.uses.all (aligned d) = true then return ⟨e,h.1,h.2.1,h.2.2⟩ else none

private def constructorRow (row : Risp.Core.Definition × Nat) : Option String := do
  if row.1.sig.result = .datum then
    let b ← constructorBody row.1
    renderFunction row.2 row.1 "Dat" (b.tree.render (argNames row.1))
  else rowText row

def constructorModule (m : Module) : Option String := do
  guard m.views.isEmpty
  let defs ← (rows m).mapM constructorRow
  return prelude ++ String.join defs

private theorem constructor_row_part (pass : constructorModule m = some bytes) (member : d ∈ m.defs) :
    ∃ i f before after, constructorRow (d,i) = some f ∧ bytes = before ++ f ++ after := by
  obtain ⟨i,lookup⟩ := List.mem_iff_getElem?.mp member
  have inside : (d,i) ∈ rows m := by simp [rows,List.mk_mem_zipIdx_iff_getElem?,lookup]
  unfold constructorModule at pass
  cases hv : m.views.isEmpty with
  | false => simp [hv,guard,failure] at pass
  | true =>
    cases hm : (rows m).mapM constructorRow with
    | none => simp [hv,hm,guard] at pass
    | some parts =>
      obtain ⟨l,f,r,ok,rfl⟩ := mapM_part hm inside
      refine ⟨i,f,prelude ++ String.join l,String.join r,ok,?_⟩
      simpa [hv,hm,guard,String.append_assoc,eq_comm] using pass

/-- Scalar functions retain their proof when linked with owned-data constructors. -/
theorem checked_mixed_scalar (pass : constructorModule m = some bytes) (member : d ∈ m.defs)
    (scalarResult : d.sig.result ≠ .datum) :
    ∃ (b : Body d) (index : Nat) (f before after : String),
      functionText index d b = some f ∧ bytes = before ++ f ++ after ∧
      ∀ ctx s targetVars, b.tree.ready ctx s (fun k i => targetVars k (argNames d i)) →
      ∀ tail args, Path m (frame s (.eval ctx d.body :: tail) args)
        (frame s tail (.value (b.kind.value ((b.tree.rename (argNames d)).eval targetVars)) :: args)) := by
  obtain ⟨i,f,l,r,ok,text⟩ := constructor_row_part pass member
  cases hb : body? d with
  | none => simp [constructorRow,scalarResult,rowText,hb] at ok
  | some b =>
    refine ⟨b,i,f,l,r,?_,text,?_⟩
    · simpa [constructorRow,scalarResult,rowText,hb] using ok
    · intro ctx s vars ready tail args
      rw [rename_eval]
      exact checked_body b m ctx s _ ready tail args

/-- Every owned-datum result in an accepted translation unit comes from the
corresponding constructor tree. All scalar leaves use the actual Rust formal
slots and every source tree node has a fresh ghost identity. -/
theorem checked_constructors (pass : constructorModule m = some bytes) (member : d ∈ m.defs)
    (datum : d.sig.result = .datum) :
    ∃ (b : OwnedBody d) (i : Nat) (funCode before after : String),
      renderFunction i d "Dat" (b.tree.render (argNames d)) = some funCode ∧
      bytes = before ++ funCode ++ after ∧
      ∀ ctx s (targetVars : Valuation), let vals := fun k id => targetVars k (argNames d id)
        b.tree.ready ctx s vals → ∀ tail args,
        Path m (frame s (.eval ctx d.body :: tail) args)
          (frame {s with nextToken := s.nextToken + b.tree.nodes} tail
            (.value (.datum (b.tree.allocate vals s.nextToken)) :: args)) ∧
        Risp.Host.eraseDatum (b.tree.allocate vals s.nextToken) = b.tree.eval vals := by
  obtain ⟨i,f,l,r,ok,text⟩ := constructor_row_part pass member
  cases hb : constructorBody d with
  | none => simp [constructorRow,hb,datum] at ok
  | some b =>
    refine ⟨b,i,f,l,r,?_,text,?_⟩
    · simpa [constructorRow,hb,datum] using ok
    · intro ctx s vars
      dsimp only
      intro ready tail args
      rw [← b.source]
      exact ⟨datum_simulation m ctx s _ b.tree ready tail args,allocation_erases ..⟩

#print axioms checked_mixed_scalar
#print axioms checked_constructors
#print axioms datum_simulation
#print axioms allocation_range
#print axioms allocation_erases
end Risp.Compiler
