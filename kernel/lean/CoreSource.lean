import CoreReader
import CoreTyping

namespace Risp.Core.Source
open Risp.LastUse.Front (Tree identifier validBinder readBytes)

abbrev Parse := Except String

private def front {α} (s : String) : Parse α := .error ("FrontError: " ++ s)
private def static {α} (s : String) : Parse α := .error ("StaticError: " ++ s)

def ident : Tree → Parse String
  | .atom n _ => if identifier n then return n else front "expected identifier"
  | _ => front "expected identifier"

def binder (t : Tree) : Parse String := do
  let n ← ident t
  if validBinder n then return n else front "reserved binder"

def elements : Tree → Parse (List Tree)
  | .seq xs _ => return xs
  | _ => front "expected list"

def offset : Tree → Nat
  | .seq _ k | .atom _ k | .num _ k _ => k

def index : Tree → Parse Bool
  | .num _ _ "0" => return false
  | .num _ _ "1" => return true
  | _ => front "invalid pair index"

mutual
def syntaxSize : Tree → Nat
  | .atom .. | .num .. => 1
  | .seq xs _ => 1 + treesSize xs
def treesSize : List Tree → Nat
  | [] => 0
  | x::xs => syntaxSize x + treesSize xs
end

def readTypeAt (bs : Bounds) : Nat → Tree → Parse Ty
  | 0, _ => front "type traversal exhausted"
  | _+1, .atom "Unit" _ => return .unit
  | _+1, .atom "Bool" _ => return .bool
  | _+1, .atom "U32" _ => return .word
  | _+1, .atom "Symbol" _ => return .symbol
  | _+1, .atom "Datum" _ => return .datum
  | _+1, .atom n _ => if (bs.lookup n).isSome then return .var n else front "unknown type"
  | fuel+1, .seq [.atom "Pair" _,a,b] _ => do return .pair (← readTypeAt bs fuel a) (← readTypeAt bs fuel b)
  | fuel+1, .seq [.atom "Fn" _, .seq args _,r] _ => do return Ty.fn (← args.mapM (readTypeAt bs fuel)) (← readTypeAt bs fuel r)
  | _+1, _ => front "invalid type"

def readType (bs : Bounds) (t : Tree) := readTypeAt bs (syntaxSize t) t

def generics (t : Tree) : Parse Bounds := do
  let gs ← (← elements t).mapM fun e => do
    match ← elements e with
    | [n] => return (← binder n,false)
    | [n,.atom "Copy" _] => return (← binder n,true)
    | _ => front "malformed type parameter"
  unless (gs.map Prod.fst).Nodup do front "duplicate type parameter"
  return gs

structure Local where
  id : Nat
  slot : Slot
  deriving Inhabited, Repr
abbrev Context := List (String × Local)

def parameters (t : Tree) (bs : Bounds) (shared : Bool) : Parse (Context × List Formal) := do
  let params ← (← elements t).mapM fun p => do
    let (m,n,k) ← match ← elements p with
      | [n,k] => pure (Mode.owned,n,k)
      | [.atom "mut" _,n,k] => pure (.mutOwner,n,k)
      | [.atom "shared" _,n,k] => if shared then pure (.shared,n,k) else front "shared lambda parameter"
      | _ => front "invalid parameter"
    let ty ← readType bs k
    let slot := if m = .shared then Slot.handle ty false else .owner ty (m = .mutOwner)
    return ((← binder n,Local.mk (offset n) slot),Formal.mk (offset n) m ty)
  let (ctx,ps) := params.unzip
  unless (ctx.map Prod.fst).Nodup do front "duplicate formal"
  return (ctx,ps)

mutual
def quoteTree : Tree → Risp.Host.HostDatum
  | .num n .. => .word n
  | .atom "#t" _ => .boolean true
  | .atom "#f" _ => .boolean false
  | .atom n _ => .symbol n
  | .seq xs _ => quoteList xs
def quoteList : List Tree → Risp.Host.HostDatum
  | [] => .nil
  | x::xs => .cons (quoteTree x) (quoteList xs)
end

def constantAt : Nat → Tree → Parse Constant
  | 0,_ => front "constant traversal exhausted"
  | _+1,.num n .. => return .literal (.word n)
  | _+1,.atom "#t" _ => return .literal (.bool true)
  | _+1,.atom "#f" _ => return .literal (.bool false)
  | _+1,.seq [.atom "unit" _] _ => return .literal .unit
  | _+1,.seq [.atom "quote" _,x] _ => return .literal (.quoted (quoteTree x))
  | _+1,.seq [.atom "symbol" _,n] _ => do return .literal (.symbol (← ident n))
  | fuel+1,.seq [.atom "pair" _,a,b] _ => do return .pair (← constantAt fuel a) (← constantAt fuel b)
  | _+1,_ => front "expected view constant"

def constant (t : Tree) := constantAt (syntaxSize t) t

def projectionAt : Nat → (ctx : List (String × (Bool × Ty))) → (b : Tree) → Parse (Ty × List Bool × List Constant)
  | 0,_,_ => front "view traversal exhausted"
  | fuel+1,ctx,b => do
    match b with
    | .seq [.atom op _,x,k,c,rest] _ =>
      if op = "let" || op = "let-mut" then
        let n ← binder x
        let t ← readType [] k
        let value ← constant c
        unless value.type = t do static "view initializer type mismatch"
        let (out,path,others) ← projectionAt fuel ((n,false,t)::ctx) rest
        return (out,path,value::others)
    | _ => pure ()
    let .seq (.atom "project" _ :: root :: fs) _ := b | front "expected view projection"
    let some (fromInput,t) := ctx.lookup (← ident root) | front "unknown view root"
    let idx ← fs.mapM index
    let some r := select t idx | static "invalid view path"
    unless fromInput do static "view-local escape"
    return (r,idx,[])

def projection (ctx : List (String × (Bool × Ty))) (b : Tree) := projectionAt (syntaxSize b) ctx b

def view (life ps out body : Tree) : Parse ViewSig := do
  let [a] ← elements life | front "expected one lifetime"
  let a ← binder a
  let [p] ← elements ps | front "expected one view formal"
  let [x,input] ← elements p | front "malformed view formal"
  let n ← binder x
  let reference := fun (t : Tree) => do
    let [.atom op _,l,k] ← elements t | front "malformed view reference"
    unless (op = "ref" || op = "ref-mut") && (← ident l) = a do front "wrong lifetime or reference mode"
    return (op == "ref-mut",← readType [] k)
  let (u,t) ← reference input
  let (m,r) ← reference out
  unless u = m do front "view changes mode"
  let (got,path,cs) ← projection [(n,true,t)] body
  unless got = r do static "view result mismatch"
  return ⟨u,t,r,path,cs⟩

structure Item where
  label : String
  sig : Sig
  ctx : Context
  body : Tree
  deriving Inhabited

structure SignatureTable where
  items : List Item := []
  views : List (String × ViewSig) := []

def collect (forms : List Tree) : Parse SignatureTable := do
  let mut tab : SignatureTable := {}
  let mut names : List String := []
  for item in forms do
    let [.atom op _,f,t,p,r,b] ← elements item | front "expected ordinary item"
    let n ← binder f
    if names.contains n then front "duplicate global"
    names := n::names
    match op with
    | "def" =>
      let bs ← generics t
      let (ctx,ps) ← parameters p bs true
      let s : Sig := ⟨bs,ps,← readType bs r⟩
      tab := {tab with items := ⟨n,s,ctx,b⟩ :: tab.items}
    | "view" => tab := {tab with views := (n,← view t p r b)::tab.views}
    | _ => front "unknown item"
  return tab

structure Pass where
  table : SignatureTable
  bs : Bounds

structure Out where
  term : Term
  ty : Ty

abbrev Build := StateT (List Definition) (Except String)
private def failB {α} (s : String) : Build α := throw ("FrontError: " ++ s)
private def badB {α} (s : String) : Build α := throw ("StaticError: " ++ s)

def make (op : Op) (k : Ty) (kids : List Term := []) : Out := ⟨node op (.value k) kids,k⟩
def literal (l : Lit) : Out := make (.literal l) l.ty

def Pass.signature (pass : Pass) (name : String) (ts : List Ty) : Build Sig := do
  let some f := pass.table.items.find? (·.label == name) | failB "unknown function"
  unless f.sig.vars.length = ts.length do failB "wrong explicit type count"
  let some s := f.sig.instantiate pass.bs ts | badB "unsatisfied type bound"
  return s

def resolvePathAt (ctx : Context) : Nat → Tree → Parse (Path × Ty × Bool)
  | 0,_ => front "place traversal exhausted"
  | _+1,.atom n _ => do
    let some ⟨id,.owner t m⟩ := ctx.lookup n | front "unknown owner"
    return (⟨id,[]⟩,t,m)
  | fuel+1,.seq [.atom "field" _,p,f] _ => do
    let (base,ty,m) ← resolvePathAt ctx fuel p
    let i ← index f
    let some k := select ty [i] | static "field of non-pair"
    return (⟨base.root,base.fields++[i]⟩,k,m)
  | _+1,_ => front "invalid place"

def resolvePath (ctx : Context) (t : Tree) := resolvePathAt ctx (syntaxSize t) t

def handle (ctx : Context) (t : Tree) : Parse (Nat × Ty × Bool) := do
  let n ← ident t
  let some ⟨id,.handle k m⟩ := ctx.lookup n | front "unresolved reference"
  return (id,k,m)

def readPlace (pass : Pass) (ctx : Context) (t : Tree) : Build Out := do
  let (p,k,_) ← resolvePath ctx t
  return make (.owner p (k.copyable pass.bs)) k


mutual
def expression : Nat → Pass → Context → Tree → Build Out
  | 0,_,_,_ => throw "Limit(preparation): expression traversal"
  | fuel+1,pass,ctx,t => do
    let sub := expression fuel pass ctx
    match t with
    | .num n .. => return literal (.word n)
    | .atom "#t" _ => return literal (.bool true)
    | .atom "#f" _ => return literal (.bool false)
    | .atom .. => readPlace pass ctx t
    | .seq [.atom "unit" _] _ => return literal .unit
    | .seq [.atom "quote" _,x] _ => return literal (.quoted (quoteTree x))
    | .seq [.atom "symbol" _,s] _ => return literal (.symbol (← ident s))
    | .seq (.atom "field" _ :: _) _ => readPlace pass ctx t
    | .seq [.atom "pair" _,a,b] _ =>
      let x ← sub a; let y ← sub b
      return make (.prim (.pair x.ty y.ty)) (.pair x.ty y.ty) [x.term,y.term]
    | .seq [.atom "if" _,c,a,b] _ =>
      let g ← sub c; let x ← sub a; let y ← sub b
      return make (.branch x.ty) x.ty [g.term,x.term,y.term]
    | .seq (.atom "begin" _ :: xs) _ =>
      let b ← block fuel pass ctx xs
      return make (.block b.ty) b.ty [b.term]
    | .seq [.atom "load" _,r] _ =>
      let (id,k,_) ← handle ctx r
      return make (.load id) k
    | .seq (.atom "fn-val" _ :: name :: ks) _ =>
      let n ← ident name; let ts ← ks.mapM (m := Parse) (readType pass.bs); let s ← pass.signature n ts
      return make (.pointer n ts) (Ty.fn (s.params.map Formal.ty) s.result)
    | .seq (.atom "invoke" _ :: f :: args) _ =>
      let x ← sub f
      let .function ins r := x.ty | badB "invocation of non-function"
      let vs ← args.mapM sub
      return make (.invoke ins.toList r) r (x.term::vs.map Out.term)
    | .seq [.atom "lambda" _,ps,r,b] atPos =>
      let (localEnv,formals) ← parameters ps [] false; let k ← readType [] r
      let body ← expression fuel {pass with bs := []} localEnv b
      let label := s!"#lambda@{atPos}"
      let sig : Sig := ⟨[],formals,k⟩
      modify (⟨label,sig,body.term⟩ :: ·)
      return make (.pointer label []) (Ty.fn (formals.map Formal.ty) k)
    | .seq (.atom op _ :: s :: arms) _ =>
      if op == "match-datum" || op == "match-ref" then
        let borrowed := op == "match-ref"
        let (guard,pre) ← if borrowed then do
          let (id,_,_) ← handle ctx s
          pure (some id,[])
        else do let x ← sub s; pure (none,[x.term])
        unless arms.length = 5 do failB "wrong match arm count"
        let mut ids : List Nat := []
        let mut terms := []
        let mut result := Ty.unit
        for (a,(tag,ks)) in arms.zip ([("nil",[]),("bool",[Ty.bool]),("num",[.word]),("sym",[.symbol]),("cons",[.datum,.datum])] : List (String × List Ty)) do
          let (.atom name _)::rest ← elements a | failB "malformed match arm"
          unless name == tag do failB "wrong match arm order"
          let (ps,b) ← match rest with
            | [x] => pure ([],x)
            | [.seq ps _,x] => if tag == "nil" then failB "nil pattern has no binders" else pure (ps,x)
            | _ => failB "malformed match pattern"
          unless ps.length = ks.length do failB "wrong pattern arity"
          let mut armEnv := ctx
          let mut seen := []
          for (p,k) in ps.zip ks do
            let n ← binder p
            if seen.contains n then failB "duplicate pattern variable"
            seen := n::seen
            ids := ids ++ [offset p]
            let slot := if borrowed && tag=="cons" then Slot.handle k false else .owner k false
            armEnv := (n,Local.mk (offset p) slot)::armEnv
          let x ← expression fuel pass armEnv b
          result := x.ty
          terms := terms ++ [x.term]
        let [i,j,k,h,tail] := ids | failB "bad match pattern"
        return make (.inspect ⟨i,j,k,h,tail⟩ guard result) result (pre++terms)
      else application fuel pass ctx (.atom op 0) (s::arms)
    | .seq (h::args) _ => application fuel pass ctx h args
    | _ => failB "empty expression"

def application : Nat → Pass → Context → Tree → List Tree → Build Out
  | 0,_,_,_,_ => throw "Limit(preparation): application traversal"
  | fuel+1,pass,ctx,head,args => do
    let prim := fun n => match n with
      | "add" => some Prim.add | "is-zero" => some .isZero | "symbol-equal" => some .symbolEqual
      | "cons" => some .cons | "bool->datum" => some .toBoolDatum
      | "u32->datum" => some .toNumDatum | "symbol->datum" => some .toSymDatum | _ => none
    let (name,types) ← match head with
      | .atom n _ => pure (n,[])
      | .seq (.atom "inst" _ :: f :: t :: ts) _ => do pure (← ident f,← (t::ts).mapM (m := Parse) (readType pass.bs))
      | _ => failB "malformed call"
    if let some op := prim name then
      unless types.isEmpty && args.length==op.interface.1.length do failB "malformed primitive"
      let operands ← args.mapM (expression fuel pass ctx)
      return make (.prim op) op.interface.2 (operands.map Out.term)
    let signature ← pass.signature name types
    unless args.length == signature.params.length do badB "wrong argument count"
    let mut operands := []
    for a in args do
      let term ← match a with
        | .seq [.atom "share" _,q] _ => do
          let (p,k,_) ← resolvePath ctx q
          pure (node (.share p) (.descriptor k) [])
        | .seq [.atom "reborrow" _,r] _ => do
          let (id,k,_) ← handle ctx r
          pure (node (.reborrow id) (.descriptor k) [])
        | _ => do pure (← expression fuel pass ctx a).term
      operands := operands ++ [term]
    return make (.call name types) signature.result operands

def block : Nat → Pass → Context → List Tree → Build Out
  | 0,_,_,_ => throw "Limit(preparation): block traversal"
  | _+1,_,_,[] => failB "missing block result"
  | fuel+1,pass,ctx,[last] => expression fuel pass ctx last
  | fuel+1,pass,ctx,s::next::rest => do
    let sub := expression fuel pass ctx
    let continuation := fun c => block fuel pass c (next::rest)
    let (.atom op _)::args ← elements s | failB "malformed statement"
    match op,args with
    | "let", [x,k,v] | "let-mut",[x,k,v] =>
      let n ← binder x; let ty ← readType pass.bs k; let value ← sub v
      let mutable := op=="let-mut"; let id := offset x
      let body ← continuation ((n,⟨id,.owner ty mutable⟩)::ctx)
      return make (.bind id mutable ty body.ty) body.ty [value.term,body.term]
    | "borrow",[r,m,src] =>
      let n ← binder r; let id := offset r
      let (p,t,_) ← resolvePath ctx src
      let (u,k,v) ← match m with
        | .atom "shared" _ => pure (false,t,none)
        | .atom "unique" _ => pure (true,t,none)
        | .seq [.atom "via" _,v] _ => do
          let label ← ident v
          let some sig := pass.table.views.lookup label | failB "unknown view"
          pure (sig.unique,sig.output,some label)
        | _ => failB "unknown borrow mode"
      let body ← continuation ((n,⟨id,.handle k u⟩)::ctx)
      return make (.borrow id u p v body.ty) body.ty [body.term]
    | _,_ =>
      let stmt ← match op,args with
        | "drop",[v] => do let x ← sub v; pure (make (.drop x.ty) .unit [x.term])
        | "touch",[r] => do let (id,_,_) ← handle ctx r; pure (make (.touch id) .unit)
        | "write-ref",[r,v] => do let (id,_,_) ← handle ctx r; pure (make (.write id) .unit [(← sub v).term])
        | "assign-root",[p,v] => do let _ ← ident p; let (q,_,_) ← resolvePath ctx p; pure (make (.setRoot q.root) .unit [(← sub v).term])
        | "replace-place",[p,v] => do let (q,_,_) ← resolvePath ctx p; pure (make (.replace q) .unit [(← sub v).term])
        | _,_ => failB "unknown statement"
      let body ← continuation ctx
      return make (.sequence body.ty) body.ty [stmt.term,body.term]
end

structure Certificate where
  image : Module
  valid : image.valid = true

def prepare (source : ByteArray) : Parse Certificate := do
  let forms ← readBytes source
  let table ← collect forms
  let mut defs := []
  for item in table.items do
    let fuel := 3 * syntaxSize item.body + 8
    let (body,lambdas) ← (expression fuel ⟨table,item.sig.vars⟩ item.ctx item.body).run []
    defs := ⟨item.label,item.sig,body.term⟩::(lambdas++defs)
  let image : Module := ⟨defs,table.views⟩
  if ok : image.valid then return ⟨image,ok⟩ else static "missing structural typing derivation"

theorem source_structural_typing (source : ByteArray) (_success : prepare source = .ok checked)
    (mem : d ∈ checked.image.defs) :
    Typed checked.image.program d.sig.vars (formals d.sig.params) d.body (.value d.sig.result) :=
  validated_module _ checked.valid _ mem
#print axioms source_structural_typing

end Risp.Core.Source
