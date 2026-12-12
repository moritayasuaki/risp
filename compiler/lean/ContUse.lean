import Lean

/-! Recheck linear control on an ownership projection of the executable IR.
Every place access is retained by resolved binder identity. Runtime data types
and evaluations are erased. An exit path is a structural path to an expression's
normal result, including the early error value of a checked-result block. -/
namespace Risp.ContUse

inductive Node where
  | atom
  | access (id : Nat)                 -- borrow, copy, projection, store, etc.
  | move (id : Nat)                   -- move the complete owner
  | bundle (left right : Node)        -- ordinary operands, statements or loop
  | branch (scrut yes no : Node)
  | block (early : Bool) (pre tail : Node)
  | pointer (name : String) (captures : Node)
  | handler (name : String) (captures : Node) -- reusable CPS function
  | fresh (target : String) (captures : Node)
  | call (name : String) (pre finalArg : Node)
  | invokeCps (calleeAndPrefix finalArg : Node)
  | resume (token arg : Node)
  deriving Repr

inductive Param where
  | data (id : Nat)
  | cont (id : Nat) (immutable : Bool) (answer : String)
  deriving Repr

structure Decl where
  name : String
  params : List Param
  result : String
  body : Node
  deriving Repr

def Decl.owner (d : Decl) : Option Nat := do
  let .cont id _ _ ← d.params.getLast? | none
  pure id

def Param.id : Param → Nat
  | .data i | .cont i _ _ => i

def Decl.signatureOK (d : Decl) : Bool :=
  d.params.map Param.id == List.range d.params.length &&
  d.params.dropLast.all (fun p => match p with | .data _ => true | _ => false) &&
  match d.params.getLast? with
    | some (.cont _ immutable answer) => immutable && answer == d.result
    | _ => true

abbrev Mode := String → Option (Option Nat)
def mode (ds : List Decl) : Mode := fun n => (ds.find? (·.name == n)).map Decl.owner
def linear (m : Mode) (n : String) : Bool := (m n).any Option.isSome
def ordinary (m : Mode) (n : String) : Bool := m n == some none

def mentions (k : Nat) : Node → Bool
  | .atom => false
  | .access i | .move i => i == k
  | .bundle a b | .block _ a b | .call _ a b | .invokeCps a b | .resume a b => mentions k a || mentions k b
  | .branch t a b => mentions k t || mentions k a || mentions k b
  | .pointer _ cs | .handler _ cs | .fresh _ cs => mentions k cs

/-- Ordinary contexts can synchronously enter a checked CPS declaration
with a fresh closure. They cannot resume or forward an existing token. -/
def dataOK (m : Mode) : Node → Bool
  | .atom | .access _ | .move _ => true
  | .bundle a b | .block _ a b => dataOK m a && dataOK m b
  | .branch t a b => dataOK m t && dataOK m a && dataOK m b
  | .pointer target caps => ordinary m target && dataOK m caps
  | .handler target caps => linear m target && dataOK m caps
  | .fresh .. | .resume .. => false
  | .invokeCps ps (.fresh f cs) => dataOK m ps && ordinary m f && dataOK m cs
  | .invokeCps .. => false
  | .call target ps last => dataOK m ps &&
    (if linear m target then
      match last with
      | .fresh f cs => ordinary m f && dataOK m cs
      | _ => false
     else ordinary m target && dataOK m last)

def neutral (m : Mode) (k : Nat) (e : Node) := !mentions k e && dataOK m e

def tailOK (m : Mode) (k : Nat) : Node → Bool
  | .resume (.move i) arg => i == k && neutral m k arg
  | .call target ps (.move i) => i == k && linear m target && neutral m k ps
  | .invokeCps ps (.move i) => i == k && neutral m k ps
  | .branch t a b => neutral m k t && tailOK m k a && tailOK m k b
  | .block false pre rest => neutral m k pre && tailOK m k rest
  | _ => false

inductive Exit where
  | ordinary
  | resumed (id : Nat)
  | forwarded (target : String) (id : Nat)
  deriving Repr

/-- Follow one possible normal path in an actual body. Exits record both
the terminal transfer and whether the same binder was touched on the way
there, including in its transfer's other arguments. -/
def paths (ds : List Decl) (k : Nat) : Node → List (Bool × Exit)
  | .branch t a b => (paths ds k a ++ paths ds k b).map (fun (used, x) => (mentions k t || used, x))
  | .block early pre rest =>
    (if early then [(mentions k pre, .ordinary)] else []) ++
      (paths ds k rest).map (fun (used, x) => (mentions k pre || used, x))
  | .resume (.move i) arg => [(mentions k arg, .resumed i)]
  | .call target ps (.move i) => [(mentions k ps, .forwarded target i)]
  | .invokeCps ps (.move i) =>
    -- Overapproximate dispatch by every CPS entry in this executable image.
    ((ds.map Decl.name).filter (linear (mode ds))).map fun name =>
      (mentions k ps, .forwarded name i)
  | _ => [(false, .ordinary)]

/-- Every checked handler value is among the dynamic exits. The same
    argument binder is transferred regardless of which target is selected. -/
theorem handler_path {ds name caps pre i k}
    (checked : dataOK (mode ds) (.handler name caps) = true) :
    (mentions k pre, .forwarded name i) ∈ paths ds k (.invokeCps pre (.move i)) := by
  simp only [dataOK, Bool.and_eq_true] at checked
  have lin := checked.1
  cases h : ds.find? (fun d => d.name == name) with
  | none => simp [linear, mode, h] at lin
  | some d =>
    have named : d.name = name := by
      simpa using (List.find?_some (p := fun e : Decl => e.name == name) h)
    simp only [paths, List.mem_map, List.mem_filter]
    exact ⟨name, ⟨⟨d, List.mem_of_find?_eq_some h, named⟩, lin⟩, rfl⟩

def validExit (m : Mode) (k : Nat) : Exit → Prop
  | .resumed i => i = k
  | .forwarded name i => i = k ∧ linear m name = true
  | .ordinary => False

theorem tail_sound {ds k e} (ok : tailOK (mode ds) k e = true) :
    ∀ (p : Bool × Exit), p ∈ paths ds k e → p.1 = false ∧ validExit (mode ds) k p.2 := by
  induction e with
  | atom | access | move | bundle | fresh | pointer | handler => simp [tailOK] at ok
  | resume token arg _ _ =>
    cases token <;> simp [tailOK,neutral] at ok
    obtain ⟨rfl,h,_⟩ := ok
    simp [paths,h,validExit]
  | call name ps final _ _ =>
    cases final <;> simp [tailOK,neutral] at ok
    obtain ⟨⟨rfl,lin⟩,h,_⟩ := ok
    simp [paths,h,validExit,lin]
  | invokeCps ps final _ _ =>
    cases final <;> simp [tailOK,neutral] at ok
    obtain ⟨rfl,h,_⟩ := ok
    intro p hp
    simp only [paths, List.mem_map, List.mem_filter] at hp
    obtain ⟨name, ⟨_, lin⟩, rfl⟩ := hp
    exact ⟨h, rfl, lin⟩
  | block early pre tail _ ih =>
    cases early <;> simp [tailOK,neutral] at ok
    obtain ⟨⟨absent,_⟩,tailOK'⟩ := ok
    simpa [paths,absent] using ih tailOK'
  | branch t a b _ iha ihb =>
    simp [tailOK,neutral] at ok
    obtain ⟨⟨⟨absent,_⟩,ha⟩,hb⟩ := ok
    intro p member
    simp [paths,absent] at member
    exact member.elim (iha ha p) (ihb hb p)

def validate (ds : List Decl) : Bool :=
  (ds.map Decl.name).eraseDups.length == ds.length && ds.all fun d =>
    d.signatureOK && match d.owner with
      | none => dataOK (mode ds) d.body
      | some k => tailOK (mode ds) k d.body

theorem all_normal_exits {ds : List Decl} {d : Decl} {k : Nat} (ok : validate ds = true)
    (mem : d ∈ ds) (held : d.owner = some k) :
    ∀ p ∈ paths ds k d.body, p.1 = false ∧ validExit (mode ds) k p.2 := by
  simp only [validate,Bool.and_eq_true] at ok
  obtain ⟨_,allDecls⟩ := ok
  have one := (List.all_eq_true.mp allDecls) d mem
  apply tail_sound
  simp only [held,Bool.and_eq_true] at one
  exact one.2

/-- Follow one dynamically allocated owner across any chain of tail calls.
Ordinary data evaluation and effects on *other* tokens are silent in this
projection. After dispatch the saved callback may succeed or fault. -/
inductive State where
  | running (decl : Decl)
  | callback
  | normal
  | failed (dispatched : Bool)

private def credit : State → Nat
  | .running _ | .failed false => 0
  | .callback | .normal | .failed true => 1

/-- Raw exits include discarding the token, resuming some other binder,
or forwarding the wrong binder. Validation rules out each such exit. -/
inductive Follow (ds : List Decl) (k : Nat) : Exit → Nat → State → Prop where
  | discard : Follow ds k .ordinary 0 .normal
  | resume (i : Nat) : Follow ds k (.resumed i) (if i == k then 1 else 0) .callback
  | forward (decl : Decl) (mem : decl ∈ ds) (cps : decl.owner.isSome = true) :
      Follow ds k (.forwarded decl.name k) 0 (.running decl)
  | wrong (name : String) (i : Nat) (different : i ≠ k) :
      Follow ds k (.forwarded name i) 0 .normal

private theorem follow_credit (ok : validExit (mode ds) k out) (h : Follow ds k out n s) :
    n = credit s := by
  cases h with
  | discard => contradiction
  | resume i => simp [validExit] at ok; simp [ok,credit]
  | forward => rfl
  | wrong _ _ different => exact False.elim (different ok.1)

/-- A touched prefix conservatively admits any count. An untouched prefix
cannot refer to this token. Path selection can end in a normal transfer or
a fault before transfer; faults from inside the callback remain distinct. -/
inductive Step (ds : List Decl) : State → Nat → State → Prop where
  | silent (s) : Step ds s 0 s
  | exitPath {d k used out extra n s} (mem : d ∈ ds) (owner : d.owner = some k)
      (path : (used,out) ∈ paths ds k d.body) (observed : used = false → extra = 0)
      (exit : Follow ds k out n s) : Step ds (.running d) (extra + n) s
  | abortPath {d k used out extra} (mem : d ∈ ds) (owner : d.owner = some k)
      (path : (used,out) ∈ paths ds k d.body) (observed : used = false → extra = 0) :
      Step ds (.running d) extra (.failed false)
  | returned : Step ds .callback 0 .normal
  | raised : Step ds .callback 0 (.failed true)

private theorem step_credit (ok : validate ds = true) (h : Step ds a n b) :
    credit a + n = credit b := by
  cases h with
  | silent => simp
  | exitPath mem owner path observed next =>
    obtain ⟨untouched,good⟩ := all_normal_exits ok mem owner _ path
    simpa [credit,observed untouched] using follow_credit good next
  | abortPath mem owner path observed =>
    have untouched := (all_normal_exits ok mem owner _ path).1
    simp [credit,observed untouched]
  | returned | raised => rfl

inductive Steps (ds : List Decl) : State → Nat → State → Prop where
  | refl (s) : Steps ds s 0 s
  | step (head : Step ds a i b) (rest : Steps ds b j c) : Steps ds a (i+j) c

private theorem walk_credit (ok : validate ds = true) (h : Steps ds a n b) :
    credit a + n = credit b := by
  induction h with
  | refl => simp
  | step head _ ih => rw [← Nat.add_assoc,step_credit ok head,ih]

theorem at_most_once (ok : validate ds = true) (run : Steps ds (.running d) n finish) :
    n ≤ 1 := by
  have h := walk_credit ok run
  cases finish with
  | running | callback | normal => simp [credit] at h; omega
  | failed spent => cases spent <;> simp [credit] at h <;> omega

theorem once_on_normal_return (ok : validate ds = true) (run : Steps ds (.running d) n .normal) :
    n = 1 := by simpa [credit] using walk_credit ok run

#print axioms at_most_once
#print axioms once_on_normal_return
#print axioms all_normal_exits
#print axioms handler_path
end Risp.ContUse
