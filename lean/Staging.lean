import Std

/-! A checked final template has holes only at typed slot calls. Linking
chooses fresh helper names and changes the operator at those calls. All
other syntax, including owner and handle occurrences, passes through.
The checker consumes a residual together with its source-origin witness. -/
namespace Risp.Staging

inductive Tree where
  | atom (s : String)
  | nil
  | cons (head tail : Tree)
  deriving DecidableEq, Repr

structure Sig where
  inputs : Tree
  output : Tree
  deriving DecidableEq, Repr

def Tree.ofList (xs : List Tree) : Tree := xs.foldr .cons .nil

def wordLiteral (s : String) : Bool :=
  let digits := s.toList
  !digits.isEmpty && digits.all Char.isDigit &&
    (digits.foldl (fun n c => n * 10 + (c.toNat - 48)) 0) < 2^32

def literalAt (ty : Tree) : Tree → Bool
  | .atom s =>
    match ty with
    | .atom "U32" => wordLiteral s
    | .atom "Bool" => s == "#t" || s == "#f"
    | _ => false
  | t => (ty == .atom "Unit" && t == Tree.ofList [.atom "unit"]) ||
      (ty == .atom "Symbol" && match t with
        | .cons (.atom "symbol") (.cons (.atom _) .nil) => true
        | _ => false)

inductive Template where
  | literal (t : Tree)
  | lifted (ty : Tree)
  | cons (head tail : Template)
  | slot (sig : Sig) (actuals : Template)
  deriving Repr

abbrev Context := List (String × Sig)

inductive Linked (privateDefs : Context) : Template → Tree → Prop where
  | lifted : literalAt ty t = true → Linked privateDefs (.lifted ty) t
  | literal : Linked privateDefs (.literal t) t
  | cons : Linked privateDefs a x → Linked privateDefs b y →
      Linked privateDefs (.cons a b) (.cons x y)
  | slot : privateDefs.lookup name = some sig → Linked privateDefs args actuals →
      Linked privateDefs (.slot sig args) (.cons (.atom name) actuals)

def checkLink (ctx : Context) : Template → Tree → Bool
  | .lifted ty, t => literalAt ty t
  | .literal a, b => a == b
  | .cons h t, .cons x y => checkLink ctx h x && checkLink ctx t y
  | .slot sig args, .cons (.atom name) ys =>
    ctx.lookup name == some sig && checkLink ctx args ys
  | _, _ => false

theorem checkLink_iff (ctx : Context) (t : Template) (actual : Tree) :
    checkLink ctx t actual = true ↔ Linked ctx t actual := by
  induction t generalizing actual with
  | lifted ty =>
    constructor
    · exact Linked.lifted
    · intro d; cases d with | lifted ok => exact ok
  | literal x =>
    simp only [checkLink, beq_iff_eq]
    constructor
    · rintro rfl; exact .literal
    · intro d; cases d; rfl
  | cons a b iha ihb =>
    cases actual with
    | cons x y =>
      rw [checkLink, Bool.and_eq_true, iha, ihb]
      constructor
      · rintro ⟨l,r⟩; exact .cons l r
      · intro d; cases d with | cons l r => exact ⟨l,r⟩
    | _ => constructor <;> intro h <;> cases h
  | slot sig args ih =>
    cases actual with
    | cons h ys =>
      cases h with
      | atom name =>
        simp only [checkLink, Bool.and_eq_true, beq_iff_eq, ih]
        constructor
        · rintro ⟨hit,d⟩; exact .slot hit d
        · intro d; cases d with | slot hit rest => exact ⟨hit, rest⟩
      | _ => constructor <;> intro h <;> cases h
    | _ => constructor <;> intro h <;> cases h

/-- A judgment can carry both a type and an input/output ownership state.
Ordinary syntax keeps its original rule. A call rule depends on the
callee's signature and the judgments for its ordered argument list. -/
structure Rules (J : Type) where
  atom : Tree → J → Prop
  scalar : Tree → J → Prop
  compose : J → J → J → Prop
  dispatch : Sig → J → J → Prop

inductive Written (r : Rules J) : Template → J → Prop where
  | literal : r.atom t j → Written r (.literal t) j
  | lifted : r.scalar ty j → Written r (.lifted ty) j
  | cons : Written r h x → Written r t y → r.compose x y z → Written r (.cons h t) z
  | call : Written r args x → r.dispatch sig x j → Written r (.slot sig args) j

inductive Checked (r : Rules J) (ctx : Context) : Tree → J → Prop where
  | literal : r.atom t j → Checked r ctx t j
  | lifted : literalAt ty t = true → r.scalar ty j → Checked r ctx t j
  | cons : Checked r ctx h x → Checked r ctx t y → r.compose x y z → Checked r ctx (.cons h t) z
  | call : ctx.lookup n = some sig → Checked r ctx args x → r.dispatch sig x j →
      Checked r ctx (.cons (.atom n) args) j

theorem linking_preserves (r : Rules J) (written : Written r source judgment)
    (linked : Linked ctx source actual) : Checked r ctx actual judgment := by
  induction written generalizing actual with
  | literal rule => cases linked; exact .literal rule
  | lifted rule => cases linked with | lifted ok => exact .lifted ok rule
  | cons _ _ rule l r =>
    cases linked with
    | cons h t => exact .cons (l h) (r t) rule
  | call _ rule ih =>
    cases linked with
    | slot hit args => exact .call hit (ih args) rule

#print axioms linking_preserves

structure Definition where
  name : String
  sig : Sig
  body : Tree
  deriving DecidableEq, Repr

structure Expected where
  name : String
  sig : Sig
  template : Template
  privateHelper : Bool
  publicEntry : Bool
  deriving Repr

/-- The effective global environment grows in allocation order. Each template
slot can name only an earlier, checked private helper with the written
signature. Base and public names cannot satisfy a private slot lookup. -/
def extend (ctx : Context) (e : Expected) : Context :=
  if e.privateHelper then (e.name,e.sig)::ctx else ctx

inductive Image : Context → List Expected → List Definition → Prop where
  | empty : Image ctx [] []
  | add : Linked ctx e.template d.body →
      e.name = d.name → e.sig = d.sig →
      Image (extend ctx e) es ds → Image ctx (e::es) (d::ds)

def checkImage : Context → List Expected → List Definition → Bool
  | _, [], [] => true
  | ctx, e::es, d::ds =>
    e.name == d.name && e.sig == d.sig && checkLink ctx e.template d.body &&
      checkImage (extend ctx e) es ds
  | _,_,_ => false

theorem checkImage_iff (ctx : Context) (es : List Expected) (ds : List Definition) :
    checkImage ctx es ds = true ↔ Image ctx es ds := by
  induction es generalizing ctx ds with
  | nil =>
    cases ds with
    | nil => exact ⟨fun _ => .empty, fun _ => rfl⟩
    | cons => constructor <;> intro d <;> cases d
  | cons e es ih =>
    cases ds with
    | nil => constructor <;> intro d <;> cases d
    | cons d ds =>
      simp only [checkImage, Bool.and_eq_true, beq_iff_eq, checkLink_iff, ih]
      constructor
      · rintro ⟨⟨⟨name,sig⟩,link⟩,tail⟩; exact .add link name sig tail
      · intro ok; cases ok with
        | add link name sig tail => exact ⟨⟨⟨name,sig⟩,link⟩,tail⟩

def publicSignatures (es : List Expected) : Context :=
  (es.filter (·.publicEntry)).map fun e => (e.name,e.sig)

structure Certified (es : List Expected) (ds : List Definition) (pub : Context) : Prop where
  linked : Image [] es ds
  uniqueNames : (ds.map Definition.name).Nodup
  interface : pub = publicSignatures es

def check (es : List Expected) (ds : List Definition) (pub : Context) : Bool :=
  checkImage [] es ds && decide (ds.map Definition.name).Nodup && pub == publicSignatures es

theorem check_iff (es : List Expected) (ds : List Definition) (pub : Context) :
    check es ds pub = true ↔ Certified es ds pub := by
  simp only [check, Bool.and_eq_true, checkImage_iff, decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨⟨linked,names⟩,pub⟩; exact ⟨linked,names,pub⟩
  · rintro ⟨linked,names,pub⟩; exact ⟨⟨linked,names⟩,pub⟩

#print axioms checkLink_iff
#print axioms checkImage_iff
#print axioms check_iff
end Risp.Staging

namespace Risp.Staging.Build
/-! Phase-indexed total evaluation for generators after slot extraction.
At the last build phase a package contains residual syntax and a proof that
its slots are linked at the declared signatures. Earlier packages are callable
build computations over the next phase's arguments. The environment for a
template is built from explicit slots and parameters only. -/

inductive Scalar where | unit | boolean | word | symbol
  deriving DecidableEq

abbrev Scalar.denote : Scalar → Type
  | .unit => Unit
  | .boolean => Bool
  | .word => UInt32
  | .symbol => String

inductive LastTy where
  | scalar (s : Scalar)
  | finalCode (signature : Sig)

inductive HigherTy (T : Type) where
  | scalar (s : Scalar)
  | code (inputs : List T) (result : T)

def Ty : Nat → Type
  | 0 => LastTy
  | d+1 => HigherTy (Ty d)

def scalarTy : (d : Nat) → Scalar → Ty d
  | 0, s => LastTy.scalar s
  | _+1, s => HigherTy.scalar s

inductive Package where
  | pack (definition : Definition) (dependencies : List Package)

def Package.interface : Package → String × Sig
  | .pack d _ => (d.name,d.sig)

structure Residual (signature : Sig) where
  ctx : Context
  template : Template
  body : Tree
  link : Linked ctx template body
  definition : Definition
  dependencies : List Package
  targets : dependencies.map Package.interface = ctx
  signature_ok : definition.sig = signature
  body_ok : definition.body = body

inductive Tuple {I : Type} (F : I → Type) : List I → Type where
  | nil : Tuple F []
  | cons : F a → Tuple F as → Tuple F (a::as)

def Meaning : (d : Nat) → Ty d → Type
  | 0, LastTy.scalar s => s.denote
  | 0, LastTy.finalCode s => Residual s
  | _+1, HigherTy.scalar s => s.denote
  | d+1, HigherTy.code args r => Tuple (Meaning d) args → Meaning d r

inductive At {I : Type} : I → List I → Type where
  | here : At a (a::as)
  | there : At a as → At a (b::as)

def Tuple.get {I : Type} {F : I → Type} {a : I} {ctx : List I}
    (xs : Tuple F ctx) (i : At a ctx) : F a :=
  match xs,i with
  | .cons x _, .here => x
  | .cons _ tail, .there j => tail.get j

def Tuple.append {I : Type} {F : I → Type} {a b : List I} :
    Tuple F a → Tuple F b → Tuple F (a ++ b)
  | .nil, ys => ys
  | .cons x xs, ys => .cons x (xs.append ys)

structure Interface (d : Nat) where
  inputs : List (Ty d)
  result : Ty d

def SlotFn (d : Nat) (i : Interface d) := Tuple (Meaning d) i.inputs → Meaning d i.result

def scalarIn (d : Nat) (s : Scalar) : s.denote → Meaning d (scalarTy d s) := by
  cases d <;> exact id

def scalarOut (d : Nat) (s : Scalar) : Meaning d (scalarTy d s) → s.denote := by
  cases d <;> exact id

inductive OpenBody (slots : List Sig) where
  | literal (t : Tree)
  | cons (h t : OpenBody slots)
  | call {sig : Sig} (i : At sig slots) (args : OpenBody slots)

def At.index {a : I} {as : List I} : At a as → Nat
  | .here => 0
  | .there i => i.index+1

def alias (n : Nat) := String.ofList (List.replicate (n+1) 'h')

private theorem alias_inj {n m : Nat} (eq : alias n = alias m) : n = m := by
  have same := congrArg List.length (String.ofList_injective eq)
  simpa using same

def table : List Sig → Nat → Context
  | [], _ => []
  | s::ss, n => (alias n,s)::table ss (n+1)

private theorem table_lookup {s : Sig} {ss : List Sig} (i : At s ss) (n : Nat) :
    (table ss n).lookup (alias (n+i.index)) = some s := by
  induction i generalizing n with
  | here => simp [table, At.index]
  | there j ih =>
    have ne : alias (n+(j.index+1)) ≠ alias n := by
      intro eq
      have := alias_inj eq
      omega
    have neq : (alias (n+(j.index+1)) == alias n) = false := beq_eq_false_iff_ne.mpr ne
    simp only [At.index, table, List.lookup, neq]
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih (n+1)

def OpenBody.shape : OpenBody ss → Template
  | .literal t => .literal t
  | .cons h t => .cons h.shape t.shape
  | .call (sig := sig) _ args => .slot sig args.shape

def OpenBody.render : OpenBody ss → Tree
  | .literal t => t
  | .cons h t => .cons h.render t.render
  | .call i args => .cons (.atom (alias i.index)) args.render

theorem openBody_linked (b : OpenBody ss) :
    Linked (table ss 0) b.shape b.render := by
  induction b with
  | literal => exact .literal
  | cons _ _ l r => exact .cons l r
  | call i _ ih => exact .slot (by simpa using table_lookup i 0) ih

-- Private helpers are named locally by their slot positions in this model.
-- The residual certificate checker separately accepts the Rust allocator's
-- names and checks the enclosing allocation order.
def capture : Tuple Residual ss → Nat → List Package
  | .nil, _ => []
  | .cons pkg rest, n =>
    .pack { pkg.definition with name := alias n } pkg.dependencies :: capture rest (n+1)

theorem capture_table (ps : Tuple Residual ss) (n : Nat) :
    (capture ps n).map Package.interface = table ss n := by
  induction ps generalizing n with
  | nil => rfl
  | cons pkg rest ih => simp [capture, table, Package.interface, pkg.signature_ok, ih]

def install {ss : List Sig} (s : Sig) (b : OpenBody ss) (ps : Tuple Residual ss) : Residual s where
  ctx := table ss 0
  template := b.shape
  body := b.render
  link := openBody_linked b
  definition := ⟨"entry",s,b.render⟩
  dependencies := capture ps 0
  targets := capture_table ps 0
  signature_ok := rfl
  body_ok := rfl

def Scalar.ty : Scalar → Tree
  | .unit => .atom "Unit"
  | .word => .atom "U32"
  | .boolean => .atom "Bool"
  | .symbol => .atom "Symbol"

def Scalar.literal : (s : Scalar) → s.denote → Tree
  | .unit, _ => Tree.ofList [.atom "unit"]
  | .word, n => .atom (toString n)
  | .boolean, b => .atom (if b then "#t" else "#f")
  | .symbol, s => Tree.ofList [.atom "symbol", .atom s]

def liftTy : (d : Nat) → Scalar → Ty d
  | 0, s => LastTy.finalCode ⟨.nil, s.ty⟩
  | d+1,s => HigherTy.code [] (scalarTy d s)

def liftScalar : (d : Nat) → (s : Scalar) → s.denote → Meaning d (liftTy d s)
  | 0, s, v => install ⟨.nil, s.ty⟩ (.literal (s.literal v)) .nil
  | d+1, s, v => fun _ => scalarIn d s v

-- The next phase starts a new local environment. Producers run in the
-- enclosing phase and supply functions for the typed slots of the new body.
mutual
  inductive Expr : (d : Nat) → List (Ty d) → List (Interface d) → Ty d → Type where
    | scalar (s : Scalar) : s.denote → Expr d g p (scalarTy d s)
    | var {d} {a : Ty d} {g : List (Ty d)} {p : List (Interface d)} : At a g → Expr d g p a
    | add : Expr d g p (scalarTy d .word) → Expr d g p (scalarTy d .word) → Expr d g p (scalarTy d .word)
    | isZero : Expr d g p (scalarTy d .word) → Expr d g p (scalarTy d .boolean)
    | equal : Expr d g p (scalarTy d .symbol) → Expr d g p (scalarTy d .symbol) → Expr d g p (scalarTy d .boolean)
    | ite : Expr d g p (scalarTy d .boolean) → Expr d g p a → Expr d g p a → Expr d g p a
    | bind : Expr d g p a → Expr d (a::g) p b → Expr d g p b
    | fold : Expr d g p (scalarTy d .word) → Expr d g p a → Expr d (a::g) p a → Expr d g p a
    | lift (s : Scalar) : Expr d g p (scalarTy d s) → Expr d g p (liftTy d s)
    | quote {d g p slots args r} :
        Producers d g p slots → Expr d args slots r → Expr (d+1) g p (HigherTy.code args r)
    | slot (i : Interface d) : At i p → Args d g p i.inputs → Expr d g p i.result
    | final {g p slots sig} : FinalProducers g p slots →
        OpenBody slots → Expr 0 g p (LastTy.finalCode sig)
  inductive Args : (d : Nat) → List (Ty d) → List (Interface d) → List (Ty d) → Type where
    | nil : Args d g p []
    | cons : Expr d g p a → Args d g p as → Args d g p (a::as)
  inductive Producers : (d : Nat) → List (Ty (d+1)) → List (Interface (d+1)) → List (Interface d) → Type where
    | nil : Producers d g p []
    | cons (i : Interface d) : Expr (d+1) g p (HigherTy.code i.inputs i.result) →
        Producers d g p is → Producers d g p (i::is)
  inductive FinalProducers : List (Ty 0) → List (Interface 0) → List Sig → Type where
    | nil : FinalProducers g p []
    | cons : Expr 0 g p (LastTy.finalCode s) → FinalProducers g p ss → FinalProducers g p (s::ss)
end

mutual
  def eval : Expr d g p t → Tuple (Meaning d) g → Tuple (SlotFn d) p → Meaning d t
    | .scalar s v, _, _ => scalarIn d s v
    | .var i, env, _ => env.get i
    | .add a b, env, slots => scalarIn d .word
        (scalarOut d .word (eval a env slots) + scalarOut d .word (eval b env slots))
    | .isZero x, env, slots => scalarIn d .boolean (scalarOut d .word (eval x env slots) == 0)
    | .equal x y, env, slots => scalarIn d .boolean
        (scalarOut d .symbol (eval x env slots) == scalarOut d .symbol (eval y env slots))
    | .ite c y n, env, slots =>
      if scalarOut d .boolean (eval c env slots) then eval y env slots else eval n env slots
    | .bind x body, env, slots => eval body (.cons (eval x env slots) env) slots
    | .fold n initial step, env, slots =>
      let count := scalarOut d .word (eval n env slots)
      count.toNat.repeat (fun acc => eval step (.cons acc env) slots) (eval initial env slots)
    | .lift s x, env, slots => liftScalar d s (scalarOut d s (eval x env slots))
    | .quote producers body, env, slots =>
      let certified := evalProducers producers env slots
      fun args => eval body args certified
    | .slot _ i actuals, env, slots => slots.get i (evalArgs actuals env slots)
    | .final (sig := sig) producers body, env, slots =>
      let captured := evalFinal producers env slots
      install sig body captured
  def evalArgs : Args d g p as → Tuple (Meaning d) g → Tuple (SlotFn d) p → Tuple (Meaning d) as
    | .nil, _, _ => .nil
    | .cons x xs, env, slots => .cons (eval x env slots) (evalArgs xs env slots)
  def evalProducers : Producers d g p is → Tuple (Meaning (d+1)) g →
      Tuple (SlotFn (d+1)) p → Tuple (SlotFn d) is
    | .nil, _, _ => .nil
    | .cons _ x xs, env, slots => .cons (eval x env slots) (evalProducers xs env slots)
  def evalFinal : FinalProducers g p ss → Tuple (Meaning 0) g →
      Tuple (SlotFn 0) p → Tuple Residual ss
    | .nil, _, _ => .nil
    | .cons x xs, env, slots => .cons (eval x env slots) (evalFinal xs env slots)
end

def tower : (d : Nat) → Sig → Ty d
  | 0, s => LastTy.finalCode s
  | d+1, s => HigherTy.code [] (tower d s)

def specialize : (d : Nat) → (s : Sig) → Meaning d (tower d s) → Residual s
  | 0, _, package => package
  | d+1, s, generator => specialize d s (generator .nil)

def generate {d s} (program : Expr d [] [] (tower d s)) : Residual s :=
  specialize d s (eval program .nil .nil)

/-- Running every build stage produces a linked final body at the public
signature. Final-phase installation is supplied by the typed template linker. -/
theorem generated_interface {d s} (program : Expr d [] [] (tower d s)) :
    let pkg := generate program
    pkg.definition.sig = s ∧ Linked pkg.ctx pkg.template pkg.definition.body := by
  let pkg := generate program
  refine ⟨pkg.signature_ok, ?_⟩
  rw [pkg.body_ok]
  exact pkg.link

theorem generated_preservation {d s} (program : Expr d [] [] (tower d s)) (r : Rules J)
    (written : Written r (generate program).template j) :
    Checked r (generate program).ctx (generate program).definition.body j :=
  linking_preserves r written (generated_interface program).2

#print axioms generated_preservation
#print axioms generated_interface
end Risp.Staging.Build

namespace Risp.Staging.Build

/-- Compare package interfaces, bodies and captured packages recursively.
Names are local to the captured slot table. Shared package identity is
unobservable to a generator; repeated captures retain both occurrences. -/
def Package.observe : Package → Tree
  | .pack d ps => Tree.ofList [d.sig.inputs,d.sig.output,d.body,Tree.ofList (ps.map observe)]

def observe {s} (p : Residual s) := (Package.pack p.definition p.dependencies).observe

end Risp.Staging.Build
