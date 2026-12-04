import CoreReplay
import CoreTransport

/-! Translation validation for the Safe Rust backend. The expression semantics
covers the emitted Copy-scalar operators. Its simulation uses the ordinary CEK
transition and retains the caller's entire store, stack and continuation. -/
namespace Risp.Compiler
open Risp.Core (Ty Term Module node)
open Risp.Machine (Context State Task Operand transition returned)
open Risp.Machine.Canonical (Path)
open Risp.CallMachine (Value Label)

inductive Scalar where
  | unit | bit | word | symbol
  deriving DecidableEq, Repr

def Scalar.ty : Scalar → Ty
  | .unit => .unit | .bit => .bool | .word => .word | .symbol => .symbol

abbrev Scalar.payload : Scalar → Type
  | .unit => Unit | .bit => Bool | .word => UInt32 | .symbol => String

def Scalar.value : (k : Scalar) → k.payload → Value
  | .unit, _ => .unit | .bit, b => .boolean b | .word, n => .word n | .symbol, s => .symbol s

/-- Typed syntax for the scalar Rust expressions emitted by compiler/src/lib.rs.
Symbols in source literals use the kernel's restricted ASCII identifier alphabet. -/
inductive Rust : Scalar → Type where
  | unit : Rust .unit
  | bit (b : Bool) : Rust .bit
  | word (n : UInt32) : Rust .word
  | symbol (s : String) (valid : Risp.LastUse.Front.validSymbol s = true) : Rust .symbol
  | variable (k : Scalar) (id : Nat) : Rust k
  | add32 (a b : Rust .word) : Rust .word
  | isZero (v : Rust .word) : Rust .bit
  | symEq (a b : Rust .symbol) : Rust .bit
  | branch (c : Rust .bit) (yes no : Rust k) : Rust k

abbrev Valuation := (k : Scalar) → Nat → k.payload

def Rust.eval (vars : Valuation) : Rust k → k.payload
  | .unit => ()
  | .bit b => b
  | .word n => n
  | .symbol s _ => s
  | .variable t id => vars t id
  | .add32 a b => a.eval vars + b.eval vars
  | .isZero a => a.eval vars == 0
  | .symEq a b => a.eval vars == b.eval vars
  | .branch c y n => if c.eval vars then y.eval vars else n.eval vars

def Rust.render (name : Nat → Nat) : Rust k → String
  | .unit => "()"
  | .bit b => toString b
  | .word n => s!"{n}u32"
  | .symbol s _ => "Sym(\"" ++ s ++ "\")"
  | .variable _ id => s!"x{name id}"
  | .add32 a b => "add32(" ++ a.render name ++ ", " ++ b.render name ++ ")"
  | .isZero a => "is_zero(" ++ a.render name ++ ")"
  | .symEq a b => "sym_eq(" ++ a.render name ++ ", " ++ b.render name ++ ")"
  | .branch c y n => "if (" ++ c.render name ++ ") { " ++ y.render name ++ " } else { " ++ n.render name ++ " }"

/-- Resolve source-local identifiers to the parameter slots used in Rust text. -/
def Rust.rename (f : Nat → Nat) : Rust k → Rust k
  | .unit => .unit | .bit b => .bit b | .word n => .word n | .symbol s h => .symbol s h
  | .variable k i => .variable k (f i)
  | .add32 a b => .add32 (a.rename f) (b.rename f)
  | .isZero a => .isZero (a.rename f)
  | .symEq a b => .symEq (a.rename f) (b.rename f)
  | .branch c y n => .branch (c.rename f) (y.rename f) (n.rename f)

theorem rename_eval (e : Rust k) (f : Nat → Nat) (v : Valuation) :
    (e.rename f).eval v = e.eval (fun k i => v k (f i)) := by
  induction e <;> simp_all [Rust.rename,Rust.eval]

theorem rename_render (e : Rust k) (f : Nat → Nat) :
    (e.rename f).render id = e.render f := by
  induction e <;> simp_all [Rust.rename,Rust.render]

/-- The source IR expression corresponding to this target tree. -/
def Rust.core : Rust k → Term
  | .unit => node (.literal .unit) (.value .unit) []
  | .bit b => node (.literal (.bool b)) (.value .bool) []
  | .word n => node (.literal (.word n)) (.value .word) []
  | .symbol s _ => node (.literal (.symbol s)) (.value .symbol) []
  | .variable t id => node (.owner ⟨id,[]⟩ true) (.value t.ty) []
  | .add32 a b => node (.prim .add) (.value .word) [a.core,b.core]
  | .isZero a => node (.prim .isZero) (.value .bool) [a.core]
  | .symEq a b => node (.prim .symbolEqual) (.value .bool) [a.core,b.core]
  | .branch (k := t) c y n => node (.branch t.ty) (.value t.ty) [c.core,y.core,n.core]

/-- Only the free locals of the particular expression must match the caller. -/
def Rust.ready (ctx : Context) (s : State) (vars : Valuation) : Rust k → Prop
  | .variable t id => ∃ r, ctx.locals.lookup id = some (.owner r) ∧
      s.store.lookup r = some (.value (t.value (vars t id)))
  | .add32 a b | .symEq a b => a.ready ctx s vars ∧ b.ready ctx s vars
  | .isZero a => a.ready ctx s vars
  | .branch c a b => c.ready ctx s vars ∧ a.ready ctx s vars ∧ b.ready ctx s vars
  | _ => True

private def frame (s : State) (tasks : List Task) (args : List Operand) : State :=
  {s with work := tasks, operands := args}

private theorem chain (a : Path m s t) (b : Path m t u) : Path m s u := by
  induction a with
  | refl => exact b
  | next e _ ih => exact .next e (ih b)

private theorem read_local (m : Module) (ctx : Context) (s : State) (k : Scalar) (id r : Nat)
    (v : k.payload) (bound : ctx.locals.lookup id = some (.owner r))
    (backing : s.store.lookup r = some (.value (k.value v))) (tail : List Task) (args : List Operand) :
    transition m (frame s (.eval ctx (Rust.variable k id).core :: tail) args) =
      .ok (frame s tail (.value (k.value v) :: args)) := by
  simp [transition,frame,Rust.core,node,Risp.Machine.termsOf,Risp.Machine.perform,
    Risp.Machine.evaluate,Risp.Machine.owner,Risp.Machine.dereference,Risp.Machine.cell,
    Risp.OwnedStore.atPath,Risp.OwnedStore.unpack,Risp.Machine.push,bound,backing,
    StateT.run,bind,StateT.bind,pure,StateT.pure,Except.bind,Except.pure,get,MonadStateOf.get,
    MonadStateOf.modifyGet,modify,modifyGet,getThe,StateT.modifyGet,StateT.get]

/-- Every expression in this Rust grammar refines a source CEK computation, for
arbitrary live caller state, numeric values, strings, and continuation. -/
theorem expression_simulation (m : Module) (ctx : Context) (s : State) (vars : Valuation)
    (e : Rust k) (ok : e.ready ctx s vars) (tail : List Task) (args : List Operand) :
    Path m (frame s (.eval ctx e.core :: tail) args)
      (frame s tail (.value (k.value (e.eval vars)) :: args)) := by
  induction e generalizing tail args with
  | unit | bit | word | symbol => exact .next rfl .refl
  | «variable» k id =>
    obtain ⟨r,h,b⟩ := ok
    exact .next (read_local m ctx s k id r _ h b tail args) .refl
  | isZero a ih =>
    exact .next rfl (.next rfl (chain (ih ok _ _) (.next rfl .refl)))
  | add32 a b ia ib | symEq a b ia ib =>
    exact .next rfl (.next rfl (chain (ia ok.1 _ _) (.next rfl (chain (ib ok.2 _ _) (.next rfl .refl)))))
  | branch c y n ic iy ino =>
    apply Path.next rfl
    apply Path.next rfl
    apply chain (ic ok.1 _ _)
    cases b : c.eval vars
    · simpa [Rust.eval,b,Scalar.value,frame] using
        (show Path m (frame s (.choose ctx y.core n.core :: tail) (.value (.boolean false) :: args))
          (frame s tail (.value (Scalar.value _ (n.eval vars)) :: args)) from
          .next rfl (.next rfl (ino ok.2.2 _ _)))
    · simpa [Rust.eval,b,Scalar.value,frame] using
        (show Path m (frame s (.choose ctx y.core n.core :: tail) (.value (.boolean true) :: args))
          (frame s tail (.value (Scalar.value _ (y.eval vars)) :: args)) from
          .next rfl (.next rfl (iy ok.2.1 _ _)))

/-- Recover a typed target tree from the independently prepared ordinary IR.
It is checked again against the entire input term before issuing a certificate. -/
abbrev AnyExpr := (k : Scalar) × Rust k

def scalar : Ty → Option Scalar
  | .unit => some .unit | .bool => some .bit | .word => some .word | .symbol => some .symbol
  | _ => none

def requireType (k : Scalar) (x : AnyExpr) : Option (Rust k) :=
  if h : x.1 = k then some (h ▸ x.2) else none

def reconstruct : Nat → Term → Option AnyExpr
  | 0, _ => none
  | fuel+1, .node op anno children => do
    let target := reconstruct fuel
    let xs := Risp.Machine.termsOf children
    match op,xs with
    | .literal .unit,[] => return ⟨_,.unit⟩
    | .literal (.bool b),[] => return ⟨_,.bit b⟩
    | .literal (.word n),[] => return ⟨_,.word n⟩
    | .literal (.symbol s),[] =>
      if h : Risp.LastUse.Front.validSymbol s = true then return ⟨_,.symbol s h⟩ else none
    | .owner ⟨id,[]⟩ true,[] => let t ← scalar anno.ty; return ⟨t,.variable t id⟩
    | .prim .add,[a,b] => return ⟨_,.add32 (← requireType .word (← target a)) (← requireType .word (← target b))⟩
    | .prim .isZero,[v] => return ⟨_,.isZero (← requireType .word (← target v))⟩
    | .prim .symbolEqual,[a,b] => return ⟨_,.symEq (← requireType .symbol (← target a)) (← requireType .symbol (← target b))⟩
    | .branch _,[c,a,b] =>
      let branchType ← scalar anno.ty
      return ⟨branchType,.branch (← requireType .bit (← target c))
        (← requireType branchType (← target a)) (← requireType branchType (← target b))⟩
    | _,_ => none

deriving instance DecidableEq for Risp.Core.Prim, Risp.Core.Lit, Risp.Core.Patterns, Risp.Core.Op,
  Risp.Core.Term, Risp.Core.Forest

def rustType : Scalar → String
  | .unit => "()" | .bit => "bool" | .word => "u32" | .symbol => "Sym"

def argNames (d : Risp.Core.Definition) (i : Nat) := (d.sig.params.map (·.id)).idxOf i

def Rust.uses : Rust k → List (Nat × Scalar)
  | .variable k i => [(i,k)]
  | .isZero x => x.uses
  | .add32 a b | .symEq a b => a.uses ++ b.uses
  | .branch c y n => c.uses ++ y.uses ++ n.uses
  | _ => []

def aligned (d : Risp.Core.Definition) (x : Nat × Scalar) : Bool :=
  d.sig.params[argNames d x.1]?.any (fun p => p.id == x.1 && p.ty == x.2.ty)

structure Body (d : Risp.Core.Definition) where
  kind : Scalar
  tree : Rust kind
  source : tree.core = d.body
  result : kind.ty = d.sig.result
  distinct : (d.sig.params.map Risp.Core.Formal.id).Nodup
  bound : tree.uses.all (aligned d) = true

mutual
def height : Term → Nat
  | .node _ _ children => forestHeight children + 1
private def forestHeight : Risp.Core.Forest → Nat
  | .nil => 0
  | .cons t ts => max (height t) (forestHeight ts)
end

def body? (d : Risp.Core.Definition) : Option (Body d) := do
  let ⟨k,e⟩ ← reconstruct (height d.body) d.body
  if h : e.core = d.body ∧ k.ty = d.sig.result ∧ (d.sig.params.map Risp.Core.Formal.id).Nodup ∧
      e.uses.all (aligned d) = true then return ⟨k,e,h.1,h.2.1,h.2.2.1,h.2.2.2⟩ else none

def renderFormal (formal : Risp.Core.Formal × Nat) : Option String := do
  let mutable ← match formal.1.mode with
    | .owned => pure "" | .mutOwner => pure "mut " | .shared => none
  let k ← scalar formal.1.ty
  return mutable ++ "x" ++ toString formal.2 ++ ": " ++ rustType k

def renderFunction (n : Nat) (d : Risp.Core.Definition) (result body : String) : Option String := do
  guard d.sig.vars.isEmpty
  let formals ← d.sig.params.zipIdx.mapM renderFormal
  return "\nfn g" ++ toString n ++ "(" ++ String.intercalate ", " formals ++ ") -> " ++
    result ++ " {\n    " ++ body ++ "\n}\n"

def functionText (n : Nat) (d : Risp.Core.Definition) (b : Body d) : Option String :=
  renderFunction n d (rustType b.kind) (b.tree.render (argNames d))

def rowText (p : Risp.Core.Definition × Nat) : Option String := do
  let b ← body? p.1
  functionText p.2 p.1 b

def rows (m : Module) :=
  m.defs.zipIdx.mergeSort (fun a b => a.1.label ≤ b.1.label)

-- An independent reference pins the helper definitions modeled by Rust.eval.
def prelude := include_str "scalar-prelude.rs"

/-- Check a full translation unit including its Safe Rust primitive prelude.
The source reader preserves declaration order. Lowering assigns its gN names in
that order and writes the functions in lexicographic order of source names. -/
def moduleText (m : Module) : Option String := do
  guard m.views.isEmpty
  let defs ← (rows m).mapM rowText
  return prelude ++ String.join defs

/-- A checked source body has a machine path for the semantics of its exact
target expression in the independently rendered function. -/
theorem checked_body (b : Body d) (m : Module) (ctx : Context) (s : State)
    (vars : Valuation) (ok : b.tree.ready ctx s vars) (tail : List Task) (args : List Operand) :
    Path m (frame s (.eval ctx d.body :: tail) args)
      (frame s tail (.value (b.kind.value (b.tree.eval vars)) :: args)) := by
  rw [← b.source]
  exact expression_simulation m ctx s vars b.tree ok tail args

theorem mapM_part {f : α → Option β} {xs : List α}
    (good : xs.mapM f = some ys) (inside : x ∈ xs) :
    ∃ before y after, f x = some y ∧ ys = before ++ y::after := by
  induction xs generalizing ys with
  | nil => contradiction
  | cons a rest ih =>
    cases ha : f a with
    | none => simp [List.mapM_cons,ha] at good
    | some head =>
      cases ht : rest.mapM f with
      | none => simp [List.mapM_cons,ha,ht] at good
      | some tail =>
        have shape : ys = head::tail := by simpa [List.mapM_cons,ha,ht,eq_comm] using good
        subst ys
        rcases List.mem_cons.mp inside with rfl | later
        · exact ⟨[],head,tail,ha,rfl⟩
        · obtain ⟨before,y,after,hit,rfl⟩ := ih ht later
          exact ⟨head::before,y,after,hit,rfl⟩

/-- Every definition of an accepted whole Rust file has a concrete printed
function in those bytes and a simulation for its body in all matching states. -/
theorem checked_module {m : Module} (pass : moduleText m = some bytes) (member : d ∈ m.defs) :
    ∃ (b : Body d) (index : Nat) (funCode before after : String),
      functionText index d b = some funCode ∧ bytes = before ++ funCode ++ after ∧
      ∀ ctx s targetVars, b.tree.ready ctx s (fun k i => targetVars k (argNames d i)) →
      ∀ tail args, Path m (frame s (.eval ctx d.body :: tail) args)
          (frame s tail (.value (b.kind.value ((b.tree.rename (argNames d)).eval targetVars)) :: args)) := by
  obtain ⟨i,lookup⟩ := List.mem_iff_getElem?.mp member
  have inRows : (d,i) ∈ rows m := by
    simp [rows,List.mk_mem_zipIdx_iff_getElem?,lookup]
  unfold moduleText at pass
  cases views : m.views.isEmpty with
  | false => simp [views,guard,failure] at pass
  | true =>
    cases mapped : (rows m).mapM rowText with
    | none => simp [views,mapped,guard] at pass
    | some parts =>
      obtain ⟨left,fn,right,fnOK,rfl⟩ := mapM_part mapped inRows
      cases body : body? d with
      | none => simp [rowText,body] at fnOK
      | some b =>
        have fnTyped : functionText i d b = some fn := by simpa [rowText,body] using fnOK
        refine ⟨b,i,fn,prelude ++ String.join left,String.join right,fnTyped,?_,?_⟩
        · simpa [views,mapped,guard,String.append_assoc,eq_comm] using pass
        · intro ctx s vars ready tail args
          rw [rename_eval]
          exact checked_body b m ctx s _ ready tail args

/-- Check the bytes observed from a compiled portable call, including
interface validation and complete host cleanup, against ordinary semantics.
The newline emitted by the executable is part of the comparison. -/
def nativeObservation (m : Module) (label : Label) (args : List Risp.Host.Input) (fuel : Nat) :
    Except String String := do
  let start ← Risp.Machine.initial m label args
  let value ← Risp.Machine.run m fuel start
  let some input := Risp.Host.encode value | throw "InterfaceError: nonportable return"
  return Risp.Core.Driver.render input ++ "\n"

theorem checkReturn_iff : nativeObservation m label args fuel = .ok observed ↔
    ∃ start value input, Risp.Machine.initial m label args = .ok start ∧
      Risp.Machine.run m fuel start = .ok value ∧ Risp.Host.encode value = some input ∧
      Risp.Core.Driver.render input ++ "\n" = observed := by
  cases hi : Risp.Machine.initial m label args with
  | error e => simp [nativeObservation,hi,bind,Except.bind]
  | ok start =>
    cases hr : Risp.Machine.run m fuel start with
    | error e => simp [nativeObservation,hi,hr,bind,Except.bind]
    | ok value =>
      cases he : Risp.Host.encode value <;> simp [nativeObservation,hi,hr,he,bind,Except.bind,pure,Except.pure,throw]

#print axioms expression_simulation
#print axioms checked_body
#print axioms checked_module
#print axioms checkReturn_iff
end Risp.Compiler
