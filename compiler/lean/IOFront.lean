import IOReader
import IOCompiler

/-! Independent elaboration of the monomorphic, immutable, higher-order I/O
fragment. Read the original bytes so primitive error sites survive lowering.
The reader tracks affine moves of whole owners and their fields across branches. -/
namespace Risp.IOFront
open IOCompiler (Expr Args Decl Val)
open IOEffects (Effect)
open IOReader (Tree)

inductive Ty where
  | strings | words | commands | bytes | signed | envMap
  | word | unit | boolean | str | pair (left right : Ty)
  | fnTy (params : List Ty) (result : Ty)
  deriving Repr, Inhabited

mutual
/-- Transparent equality keeps source-image theorems reducible in Lean's kernel. -/
def Ty.same : Ty → Ty → Bool
  | .signed, .signed | .envMap, .envMap
  | .bytes, .bytes | .words, .words | .commands, .commands
  | .word, .word | .strings, .strings | .unit, .unit | .boolean, .boolean | .str, .str => true
  | .pair a b, .pair x y => a.same x && b.same y
  | .fnTy ps r, .fnTy qs t => sameParams ps qs && r.same t
  | _, _ => false
def Ty.sameParams : List Ty → List Ty → Bool
  | [], [] => true
  | x::xs, y::ys => x.same y && sameParams xs ys
  | _, _ => false
end

mutual
theorem Ty.same_iff (a b : Ty) : a.same b = true ↔ a = b := by
  cases a with
  | word | unit | boolean | str | strings | words | commands | bytes | signed | envMap => cases b <;> simp [Ty.same]
  | pair l r => cases b <;> simp [Ty.same, Ty.same_iff l, Ty.same_iff r]
  | fnTy ps r => cases b <;> simp [Ty.same, Ty.sameParams_iff ps, Ty.same_iff r]
theorem Ty.sameParams_iff (ps qs : List Ty) : sameParams ps qs = true ↔ ps = qs := by
  cases ps with
  | nil => cases qs <;> simp [sameParams]
  | cons p ps => cases qs <;> simp [sameParams, Ty.same_iff p, Ty.sameParams_iff ps]
end

instance : BEq Ty := ⟨Ty.same⟩

instance : DecidableEq Ty := fun a b =>
  if h : a.same b = true then isTrue ((Ty.same_iff a b).mp h)
  else isFalse fun eq => h ((Ty.same_iff a b).mpr eq)

inductive ABI where
  | plain | host | closurePlain | closureHost
  deriving BEq, Inhabited

def ABI.usesHost : ABI → Bool
  | .host | .closureHost => true
  | _ => false

def ABI.usesClosures : ABI → Bool
  | .closurePlain | .closureHost => true
  | _ => false

def ABI.ofFeatures (host closures : Bool) : ABI :=
  if closures then (if host then .closureHost else .closurePlain)
  else (if host then .host else .plain)

def ABI.params (abi : ABI) (params : List String) (host : String) : String :=
  ", ".intercalate (if abi.usesHost then params ++ [host] else params)

def ABI.result (abi : ABI) (ty : String) : String :=
  if abi.usesHost then "std::io::Result<" ++ ty ++ ">" else ty

def Ty.rust (abi : ABI) : Ty → String
  | .unit => "()"
  | .word => "u32"
  | .signed => "i64"
  | .envMap => "std::collections::BTreeMap<String, String>"
  | .str => "String"
  | .strings => "Vec<String>"
  | .words => "Vec<u32>"
  | .commands => "Vec<Vec<String>>"
  | .bytes => "Vec<u8>"
  | .boolean => "bool"
  | .pair l r => "(" ++ l.rust abi ++ ", " ++ r.rust abi ++ ")"
  | .fnTy ps r =>
    let sig := "(" ++ abi.params (ps.map (·.rust abi)) "&mut dyn HostIo" ++ ") -> " ++ abi.result (r.rust abi)
    if abi.usesClosures then "std::rc::Rc<dyn Fn" ++ sig ++ ">" else "fn" ++ sig

mutual
def Ty.usesList : Ty → Bool
  | .strings | .words | .commands | .envMap => true
  | .fnTy ps r => usesLists ps || r.usesList
  | .pair a b => a.usesList || b.usesList
  | _ => false
def Ty.usesLists : List Ty → Bool
  | [] => false
  | p::ps => p.usesList || usesLists ps
end

mutual
def Ty.usesSigned : Ty → Bool
  | .signed => true
  | .fnTy ps r => usesSignedParams ps || r.usesSigned
  | .pair a b => a.usesSigned || b.usesSigned
  | _ => false
def Ty.usesSignedParams : List Ty → Bool
  | [] => false
  | t::ts => t.usesSigned || usesSignedParams ts
end

def Ty.portable : Ty → Bool
  | .fnTy .. => false
  | .pair a b => a.portable && b.portable
  | _ => true

/-- How many times a callback in a value, and then in its result, can be invoked. -/
def Ty.callbackDepth : Ty → Nat
  | .fnTy _ result => 1 + result.callbackDepth
  | .pair a b => max a.callbackDepth b.callbackDepth
  | _ => 0

def Ty.ofVal : Val → Option Ty
  | .unit => some .unit
  | .word _ => some .word
  | .signed _ => some .signed
  | .envMap _ => some .envMap
  | .str _ => some .str
  | .strings _ => some .strings
  | .words _ => some .words
  | .commands _ => some .commands
  | .bytes _ => some .bytes
  | .boolean _ => some .boolean
  | .pair l r => return .pair (← ofVal l) (← ofVal r)
  | .fnVal _ | .closed .. => none

private def parseTy : Tree → Except String Ty
  | .atom "Unit" _ => pure .unit
  | .atom "U32" _ => pure .word
  | .atom "I64" _ => pure .signed
  | .group [.atom "Map" _, .atom "String" _] _ => pure .envMap
  | .atom "Bool" _ => pure .boolean
  | .atom "String" _ => pure .str
  | .atom "Bytes" _ => pure .bytes
  | .group [.atom "List" _, .atom "U32" _] _ => pure .words
  | .group [.atom "List" _, .group [.atom "List" _, .atom "String" _] _] _ => pure .commands
  | .group [.atom "List" _, .atom "String" _] _ => pure .strings
  | .group [.atom "Pair" _,a,b] _ => return .pair (← parseTy a) (← parseTy b)
  | .group [.atom "Fn" _,.group ps _,r] _ => return .fnTy (← ps.mapM parseTy) (← parseTy r)
  | _ => throw "outside the I/O checker's type grammar"

abbrev effects := Effect.all

private def hostOp (name : String) : Option (Effect × Bool) :=
  let recover := name.startsWith "try-"
  let base := if recover then (name.drop 4).toString else name
  (effects.find? (·.name == base)).map (·, recover)

private def scalarOp : String → Option (IOCompiler.ScalarOp × List Ty × Ty)
  | "add" => some (.add, [.word, .word], .word)
  | "is-zero" => some (.isZero, [.word], .boolean)
  | "string-contains" => some (.contains, [.str, .str], .boolean)
  | "string-equal" => some (.strEq, [.str, .str], .boolean)
  | "string-concat" => some (.concat, [.str, .str], .str)
  | "i64-ge" => some (.signedGe,[.signed,.signed],.boolean)
  | "format-u32" => some (.formatWord, [.word], .str)
  | _ => none

private def wordLiteral (s : String) : Option UInt32 := do
  let n ← LastUse.Front.numeral s
  guard (n < 2^32)
  return n.toUInt32

mutual
/-- On the checked grammar an operation can only occur as a group head.
Scan all bodies, including unselected branches and inner lambdas, because
function pointer types share the calling convention of the enclosing module. -/
private def hasHost : Tree → Bool
  | .group xs _ =>
    (match xs with
     | .atom n _ :: _ => (hostOp n).isSome
     | _ => false) || childrenHaveHost xs
  | _ => false
private def childrenHaveHost : List Tree → Bool
  | [] => false
  | t::ts => hasHost t || childrenHaveHost ts
end

private def binder (s : String) : Except String String := do
  let reserved : List String := [
    "Unit", "Bool", "U32", "I64", "Map", "Symbol", "String", "Bytes", "Datum", "Pair", "Fn", "Copy", "def", "view",
    "ref", "ref-mut", "mut", "shared", "unique", "via", "project", "field", "share", "reborrow",
    "unit", "symbol", "quote", "pair", "cons", "bool->datum", "symbol->datum", "u32->datum",
    "add", "is-zero", "symbol-equal", "if", "begin", "inst", "fn-val", "invoke", "lambda",
    "load", "match-datum", "match-ref", "nil", "bool", "num", "sym", "let", "let-mut", "borrow",
    "assign-root", "replace-place", "write-ref", "touch", "drop", "Json", "List", "Map", "for-each",
    "list", "list-push", "list-len", "list-get-or", "map-empty", "map-put", "map-len", "map-has",
    "map-get-or", "map-keys", "string-trim", "string-split", "string-join", "parse-u32",
    "path-name", "path-parent", "path-join", "json-parse", "json-number", "json-stringify",
    "json-kind", "json-string", "json-bool", "json-null", "json-array", "json-object", "json-get",
    "json-as-string", "json-as-number", "json-as-bool", "json-as-array", "json-as-object",
    "csv-parse", "csv-stringify"]
  unless LastUse.Front.identifier s && !reserved.contains s &&
    (hostOp s).isNone && (scalarOp s).isNone do throw s!"invalid binder {s}"
  return s

structure Header where
  name : String
  params : List (String × Ty)
  result : Ty
  body : Tree
  deriving Inhabited

private def parameters (args : List Tree) : Except String (List (String × Ty)) := do
  let ps ← args.mapM fun
    | .group [.atom n _,ty] _ => return (← binder n, ← parseTy ty)
    | _ => throw "expected an immutable owned parameter"
  unless (ps.map Prod.fst).Nodup do throw "duplicate parameter"
  return ps

private def header : Tree → Except String Header
  | .group [.atom "def" _,.atom name _,.group [] _,.group args _,result,body] _ => do
    return ⟨← binder name, ← parameters args, ← parseTy result, body⟩
  | _ => throw "expected a monomorphic function declaration"

private def signature : Effect → List Ty × Ty
  | .print | .eprint => ([.str],.unit)
  | .readLine => ([],.str)
  | .nextLine => ([],.pair .boolean .str)
  | .readFile => ([.str],.str)
  | .writeFile | .copyFile | .renamePath => ([.str,.str],.unit)
  | .removeFile | .makeDir | .removeDir => ([.str],.unit)
  | .glob => ([.str,.str],.strings)
  | .signalPending => ([],.boolean)
  | .listDir => ([.str],.strings)
  | .envGet => ([.str],.pair .boolean .str)
  | .runProcess => ([.str,.strings],.pair .word (.pair .str .str))
  | .readFileBytes => ([.str],.bytes)
  | .writeFileBytes => ([.str,.bytes],.unit)
  | .readStdinBytes => ([.word],.bytes)
  | .writeStdoutBytes | .writeStderrBytes => ([.bytes],.unit)
  | .runPipeline => ([.commands,.str,.str],.words)
  | .pipelineBytes => ([.commands,.bytes],.pair .words .bytes)
  | .fileInfo => ([.str], .pair .str (.pair .signed .signed))
  | .unixTime => ([],.signed)
  | .sleepMs => ([.word],.unit)
  | .appendFile => ([.str,.str],.unit)
  | .tempFile => ([],.str)
  | .runProcessWith => ([.str,.strings,.str,.envMap,.word],.pair .word (.pair .str .str))
  | .replaceCopy => ([.str,.str],.unit)
  | .pathWithin => ([.str,.str],.boolean)

private abbrev Scope := List (String × (Nat × Ty))
def Ty.copyable : Ty → Bool
  | .signed | .word | .unit | .boolean | .fnTy .. => true
  | .envMap | .str | .strings | .bytes | .words | .commands => false
  | .pair a b => a.copyable && b.copyable

/-- A move invalidates the selected place, its parents, and its descendants. -/
structure Place where
  id : Nat
  fields : List Nat
  deriving BEq, ReflBEq, LawfulBEq, DecidableEq

def Place.overlaps (a b : Place) : Bool :=
  a.id == b.id && (a.fields.isPrefixOf b.fields || b.fields.isPrefixOf a.fields)

def access (moved : List Place) (p : Place) (ty : Ty) : Except String (List Place) :=
  if moved.any (·.overlaps p) then .error "access to a possibly moved place"
  else .ok (if ty.copyable then moved else p :: moved)

theorem moved_unavailable (past : List Place) (p : Place) (ty : Ty) :
    access (p :: past) p ty = .error "access to a possibly moved place" := by
  simp [access, Place.overlaps]

theorem access_available {past next : List Place} {p : Place} {ty : Ty}
    (ok : access past p ty = .ok next) : ∀ q ∈ past, q.overlaps p = false := by
  unfold access at ok
  split at ok <;> simp_all

private def joinMoved (left right : List Place) :=
  (left.filter fun p => !right.contains p) ++ right

private theorem mem_joinMoved (p : Place) (a b : List Place) :
    p ∈ joinMoved a b ↔ p ∈ a ∨ p ∈ b := by
  by_cases hb : p ∈ b <;> simp_all [joinMoved, List.mem_filter]

/-- A place available after a conditional overlaps no move from either arm. -/
theorem available_after_join (left right after : List Place) (p : Place) (ty : Ty)
    (ok : access (joinMoved left right) p ty = .ok after) :
    ∀ moved, moved ∈ left ∨ moved ∈ right → moved.overlaps p = false := by
  intro q member
  exact access_available ok q ((mem_joinMoved q left right).mpr member)

/-- A successful affine access
consumes the owner or field and prevents an immediate second access. -/
theorem affine_access_once {past next : List Place} {p : Place} {ty : Ty}
    (affine : ty.copyable = false) (ok : access past p ty = .ok next) :
    access next p ty = .error "access to a possibly moved place" := by
  unfold access at ok
  split at ok
  · contradiction
  · simp [affine] at ok
    rw [← ok, moved_unavailable]

structure Definition where
  name : String
  params : List Ty
  result : Ty
  decl : Decl
  bodyOffset : Nat
  isPublic : Bool
  /-- Lifted functions take the captured values before the explicit parameters. -/
  captureCount : Nat := 0
  /-- Types of local bindings used to render copies of shared closure handles. -/
  locals : List (Nat × Ty) := []
  listBody : Bool := false
  signedBody : Bool := false

abbrev Module := List Definition

def Module.usesSigned (m : Module) : Bool :=
  m.any fun f => f.signedBody || f.result.usesSigned || f.params.any Ty.usesSigned

def Module.hasClosures (m : Module) : Bool := m.any fun d => d.captureCount != 0

/-- A function item can be stored in a local even when its full type does not
occur in a formal. Include the first invocation of each such item. -/
def Module.callbackDepth (m : Module) : Nat :=
  m.foldl (fun bound f =>
    f.params.foldl (fun n t => max n t.callbackDepth) (max bound (1 + f.result.callbackDepth))) 1

def Module.decls (m : Module) : List (String × Decl) := m.map fun f => (f.name,f.decl)

def Module.checkEntry (m : Module) (name : String) (args : List Val) : Except String Definition := do
  let some tys := args.mapM Ty.ofVal | throw "entry argument is not portable"
  let some f := m.find? (fun f => f.isPublic && f.name == name) | throw "unknown public entry"
  unless f.result.portable do throw "entry result is not portable"
  unless tys == f.params do throw "entry argument type mismatch"
  return f

private theorem mapped_portable {vs : List Val} {ts : List Ty} (ok : vs.mapM Ty.ofVal = some ts) :
    ∀ v ∈ vs, (Ty.ofVal v).isSome = true := by
  induction vs generalizing ts with
  | nil => simp
  | cons x xs ih =>
    cases hx : Ty.ofVal x with
    | none => simp [hx] at ok
    | some t =>
      cases hs : xs.mapM Ty.ofVal with
      | none => simp [hx, hs] at ok
      | some rest => simpa [hx] using ih hs

theorem Module.checkEntry_args_portable {m name args f} (ok : Module.checkEntry m name args = .ok f) :
    ∀ v ∈ args, (Ty.ofVal v).isSome = true := by
  cases h : args.mapM Ty.ofVal with
  | none => simp [Module.checkEntry, h, throw] at ok
  | some ts => exact mapped_portable h

private def argScope (params : List (String × Ty)) : Scope :=
  params.zipIdx.map fun ((n,t),i) => (n,i,t)

private def offset : Tree → Nat
  | .atom _ i | .group _ i | .text _ i => i

private structure Flow where
  abi : ABI
  nextId : Nat
  moved : List Place := []
  definitions : Module := []
  locals : List (Nat × Ty) := []
  listBody : Bool := false
  signedBody : Bool := false

private abbrev Resolve := StateT Flow (Except String)

private def place (env : Scope) : Tree → Except String (Nat × List Nat × Ty)
  | .atom n _ => do
    let some (i,ty) := env.lookup n | throw s!"unbound variable {n}"
    return (i,[],ty)
  | .group [.atom "field" _,subject,.atom index _] _ => do
    let (id,fields,.pair a b) ← place env subject | throw "expected pair place"
    match index with
    | "0" => return (id,fields ++ [0],a)
    | "1" => return (id,fields ++ [1],b)
    | _ => throw "invalid field index"
  | _ => throw "expected place"

private def argsOf (xs : List (Expr × Ty)) : Args :=
  xs.foldr (fun (e,_) tail => .cons e tail) .nil

/-- Find free uses in value position, including uses needed by deeper lambdas.
The scope of a block binding starts after its initializer. -/
private def freeUses (bound : List String) : Tree → List String
  | .text .. => []
  | .atom n _ => if bound.contains n then [] else [n]
  | .group [.atom "lambda" _, .group ps _, _, b] _ =>
    let names := ps.filterMap fun | .group [.atom n _, _] _ => some n | _ => none
    freeUses (names ++ bound) b
  | .group (.atom "fn-val" _ :: _) _ => []
  | .group [.atom "field" _, p, _] _ => freeUses bound p
  | .group (.atom "begin" _ :: ss) _ => blockUses bound ss
  | .group (_::xs) _ => childrenUses bound xs
  | .group [] _ => []
where
  blockUses (bound : List String) : List Tree → List String
    | [] => []
    | .group [.atom "let" _, .atom n _, _, rhs] _ :: rest =>
      freeUses bound rhs ++ blockUses (n::bound) rest
    | s::rest => freeUses bound s ++ blockUses bound rest
  childrenUses (bound : List String) : List Tree → List String
    | [] => []
    | a::as => freeUses bound a ++ childrenUses bound as

private def capturesOf (env : Scope) (params : List (String × Ty)) (body : Tree) : Scope :=
  let names := (freeUses (params.map Prod.fst) body).eraseDups
  let used := names.filterMap fun n => (env.lookup n).map (n, ·)
  used.mergeSort fun a b => a.2.1 ≤ b.2.1

mutual
private def expr (headers : List Header) (env : Scope) : Nat → Tree → Resolve (Expr × Ty)
  | 0,_ => throw "expression exceeds source size"
  | k+1,tree => do
    match tree with
    | .text s _ => return (.lit (.str s),.str)
    | .atom "#t" _ => return (.lit (.boolean true),.boolean)
    | .atom "#f" _ => return (.lit (.boolean false),.boolean)
    | .atom _ _ | .group (.atom "field" _ :: _) _ =>
      if let .atom n _ := tree then
        if let some w := wordLiteral n then return (.lit (.word w),.word)
        if let some i := IOReader.signedLiteral n then
          modify fun st => {st with signedBody := true}
          return (.lit (.signed i),.signed)
      let (id,path,ty) ← StateT.lift (place env tree)
      let moved ← StateT.lift (access (← get).moved ⟨id,path⟩ ty)
      modify fun st => {st with moved}
      return (.place id path,ty)
    | .group [.atom "map-empty" _,.atom "String" _] _ => do
      modify fun st => {st with listBody := true}
      return (.lit (.envMap []),.envMap)
    | .group (.atom "list" _ :: .group [.atom "List" _, .atom "String" _] _ :: items) _ => do
      let commands ← items.mapM fun
        | .group (.atom "list" _ :: .atom "String" _ :: arg) _ => arg.mapM fun
          | .text s _ => pure s
          | _ => throw "checked argv literals require strings"
        | _ => throw "expected literal command"
      modify fun st => {st with listBody := true}
      return (.lit (.commands commands), .commands)
    | .group (.atom "list" _ :: .atom "U32" _ :: items) _ => do
      let words ← items.mapM fun
        | .atom s _ => (wordLiteral s).elim (throw "expected word") pure
        | _ => throw "checked word lists require literals"
      modify fun st => {st with listBody := true}
      return (.lit (.words words), .words)
    | .group (.atom "list" _ :: .atom "String" _ :: items) _ => do
      let strings ← items.mapM fun
        | .text s _ => pure s
        | _ => throw "checked list constructors require string literals"
      modify fun st => {st with listBody := true}
      return (.lit (.strings strings),.strings)
    | .group [.atom "unit" _] _ => return (.lit .unit,.unit)
    | .group [.atom "pair" _,a,b] _ =>
      let (x,tx) ← expr headers env k a
      let (y,ty) ← expr headers env k b
      return (.pair x y,.pair tx ty)
    | .group [.atom "if" _,c,y,n] _ =>
      let (cond,.boolean) ← expr headers env k c | throw "expected Bool condition"
      let before := (← get).moved
      let (yes,ty) ← expr headers env k y
      let left := (← get).moved
      modify fun st => {st with moved := before}
      let (no,tn) ← expr headers env k n
      modify fun st => {st with moved := joinMoved left st.moved}
      unless ty == tn do throw "branch type mismatch"
      return (.branch cond yes no,ty)
    | .group [.atom "fn-val" _, .atom name _] _ =>
      let some f := headers.find? (·.name == name) | throw s!"unknown function {name}"
      let ty := Ty.fnTy (f.params.map Prod.snd) f.result
      return (.fnVal name (ty.rust (← get).abi), ty)
    | .group (.atom "invoke" _ :: callee :: params) _ => do
      let (target,.fnTy ps r) ← expr headers env k callee | throw "expected function value"
      let xs ← params.mapM (expr headers env k)
      unless xs.map Prod.snd == ps do throw "wrong invoke argument types"
      return (.invoke target (argsOf xs), r)
    | .group [.atom "lambda" _, .group args _, result, body] _ => do
      let ps ← StateT.lift (parameters args)
      let r ← StateT.lift (parseTy result)
      let captures := capturesOf env ps body
      let allParams := captures.map (fun (n,_,t) => (n,t)) ++ ps
      let locals := argScope allParams
      let outer ← get
      let moved ← StateT.lift (captures.foldlM (fun moved (_,i,t) => access moved ⟨i,[]⟩ t) outer.moved)
      set ({abi := outer.abi, nextId := locals.length, definitions := outer.definitions} : Flow)
      let (e,ty) ← expr headers locals k body
      unless ty == r do throw "lambda result type mismatch"
      let inner ← get
      let name := s!"#lambda{inner.definitions.length}"
      let f := Definition.mk name (allParams.map Prod.snd) r ⟨locals.map (·.2.1), e⟩
        (offset body) false captures.length inner.locals inner.listBody inner.signedBody
      set {outer with moved, definitions := f :: inner.definitions}
      let ptr := Ty.fnTy (ps.map Prod.snd) r
      let item := if captures.isEmpty then Expr.fnVal name (ptr.rust outer.abi)
                  else Expr.close name (ptr.rust outer.abi)
                    (captures.foldr (fun (_,i,_) tail => .cons (.place i []) tail) .nil)
      return (item, ptr)
    | .group (.atom "begin" _ :: ss) _ =>
      let (body,ty) ← block headers env k ss
      return (.block body,ty)
    | .group (.atom name _ :: args) off =>
      if let some (op,params,result) := scalarOp name then
        let xs ← args.mapM fun arg => do
          if let .ok (id,path,ty) := place env arg then
            -- A scalar query may inspect the same String place again later.
            let _ ← StateT.lift (access (← get).moved ⟨id,path⟩ ty)
            pure (Expr.place id path,ty)
          else expr headers env k arg
        unless xs.map Prod.snd == params do throw s!"invalid operands for {name}"
        return (.scalar op (argsOf xs),result)
      let xs ← args.mapM (expr headers env k)
      let got := xs.map Prod.snd
      if let some (op,recover) := hostOp name then
        let (params,result) := signature op
        if result.usesList then modify fun st => {st with listBody := true}
        if result.usesSigned then modify fun st => {st with signedBody := true}
        unless got == params do throw s!"invalid operands for {name}"
        return (.host op ⟨off,recover⟩ (argsOf xs),if recover then .pair .boolean (.pair result .str) else result)
      let some f := headers.find? (·.name == name) | throw s!"unknown function {name}"
      unless got == f.params.map Prod.snd do throw s!"call type mismatch for {name}"
      return (.call name (argsOf xs),f.result)
    | _ => throw "outside the I/O checker's expression grammar"

private def block (headers : List Header) (env : Scope) : Nat → List Tree → Resolve (Expr × Ty)
  | 0,_ => throw "block exceeds source size"
  | _,[] => throw "empty begin"
  | k+1,[last] => expr headers env k last
  | k+1,stmt::rest => do
    match stmt with
    | .group [.atom "let" _,.atom n _,annotation,rhs] _ =>
      let ty ← StateT.lift (parseTy annotation)
      let n ← StateT.lift (binder n)
      let (x,tx) ← expr headers env k rhs
      unless tx == ty do throw "let type mismatch"
      let id := (← get).nextId
      modify fun st => {st with nextId := id+1, locals := (id,ty) :: st.locals}
      let (b,tb) ← block headers ((n,(id,ty))::env) k rest
      return (.bind id (ty.rust (← get).abi) x b,tb)
    | _ =>
      let (x,_) ← match stmt with
        | .group [.atom "drop" _,rhs] _ => expr headers env k rhs
        | .group (.atom op _ :: _) _ => do
          let some (effect, false) := hostOp op | throw "unsupported block statement"
          unless (signature effect).2 == .unit do throw "expected Unit host operation"
          expr headers env k stmt
        | _ => throw "unsupported block statement"
      let (b,tb) ← block headers env k rest
      return (.dropThen x b,tb)
end

private def elaborate (headers : List Header) (fuel : Nat) (abi : ABI) : Except String Module := do
  let mut definitions : Module := []
  for h in headers do
    let ids := argScope h.params
    let ((body,ty),st) ← (expr headers ids fuel h.body).run
      {abi, nextId := ids.length, definitions}
    unless ty == h.result do throw s!"result type mismatch for {h.name}"
    let f := Definition.mk h.name (h.params.map Prod.snd) h.result
      ⟨ids.map (·.2.1),body⟩ (offset h.body) true 0 st.locals st.listBody st.signedBody
    definitions := f :: st.definitions
  return definitions.reverse

def prepare (bytes : ByteArray) : Except String Module := do
  let headers ← (← IOReader.read bytes).mapM header
  unless (headers.map Header.name).Nodup do throw "duplicate function"
  let host := headers.any (hasHost ·.body)
  let module ← elaborate headers (bytes.size+2) (ABI.ofFeatures host false)
  if module.hasClosures then elaborate headers (bytes.size+2) (ABI.ofFeatures host true) else return module

private def fromHex : List Char → Except String (List UInt8)
  | [] => .ok []
  | a::b::tail => do
    let digit (c : Char) := "0123456789abcdef".toList.idxOf c.toLower
    let x := digit a
    let y := digit b
    unless x < 16 && y < 16 do throw "invalid hexadecimal digit"
    return (16*x + y).toUInt8 :: (← fromHex tail)
  | [_] => .error "hex input needs pairs of digits"

private def value : Tree → Except String Val
  | .atom "unit" _ => pure .unit
  | .group [.atom "boolean" _,.atom "#t" _] _ => pure (.boolean true)
  | .group [.atom "boolean" _,.atom "#f" _] _ => pure (.boolean false)
  | .group [.atom "string" _,.text s _] _ => pure (.str s)
  | .group [.atom "bytes" _,.text s _] _ => return .bytes (← fromHex s.toList)
  | .group [.atom "i64" _,.atom n _] _ => do
    let some i := IOReader.signedDecimal n | throw "expected a signed 64-bit decimal"
    return .signed i
  | .group (.atom "map" _ :: xs) _ => do
    let entries ← xs.mapM fun
      | .group [.group [.atom "string" _,.text key _] _, .group [.atom "string" _,.text v _] _] _ =>
        pure (key,v)
      | _ => throw "expected String keys and values in the portable environment map"
    unless (entries.map Prod.fst).Nodup do throw "duplicate portable map key"
    return .envMap (entries.mergeSort fun a b => a.1 ≤ b.1)
  | .group [.atom "word" _,.atom n _] _ => do
    let some w := wordLiteral n | throw "expected a U32 word"
    return .word w
  | .group (.atom "list" _ :: xs) _ => do
    let ss ← xs.mapM fun
      | .group [.atom "string" _,.text s _] _ => pure s
      | _ => throw "expected String in portable string list"
    return .strings ss
  | .group [.atom "pair" _,a,b] _ => return .pair (← value a) (← value b)
  | _ => throw "expected a portable I/O value"

def input (s : String) : Except String Val := do
  let [t] ← IOReader.readString s | throw "expected a single input value"
  value t

/-- The formal type disambiguates empty portable lists. -/
private def inputAt : Ty → Tree → Except String Val
  | .words, .group (.atom "list" _ :: xs) _ => do
    let words ← xs.mapM fun x => do
      let .word n ← value x | throw "expected U32"
      pure n
    return .words words
  | .commands, .group (.atom "list" _ :: xs) _ => do
    let cmds ← xs.mapM fun x => do
      let .strings ss ← value x | throw "expected argv"
      pure ss
    return .commands cmds
  | .pair a b, .group [.atom "pair" _,l,r] _ => return .pair (← inputAt a l) (← inputAt b r)
  | _, t => value t

def Module.inputs (m : Module) (name : String) (raw : List String) : Except String (List Val) := do
  let some f := m.find? (fun f => f.isPublic && f.name == name) | throw "unknown public entry"
  unless f.params.length == raw.length do throw "entry argument count mismatch"
  (f.params.zip raw).mapM fun (ty,s) => do
    let [tree] ← IOReader.readString s | throw "expected a single input value"
    inputAt ty tree

end Risp.IOFront
