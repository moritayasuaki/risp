import CompilerDatum
import SpineMachine

/-! Exact translation validation for the three shipped library procedures.
Shared Rust match bindings only expose immutable child references; the program
can recur on a selected child of a cons. Each Rust body is rendered from the
same term that is interpreted by the target model. -/
namespace Risp.Compiler.Library
open Risp.Host (HostDatum Input)
open Risp.Core.Library (Returns image outerCons tailCount)

inductive Answer where | bit | word

abbrev Answer.payload : Answer → Type
  | .bit => Bool | .word => UInt32

private def Answer.rust : Answer → String
  | .bit => "bool" | .word => "u32"
private def literal : (k : Answer) → k.payload → String
  | .bit, b => toString b | .word, n => s!"{n}u32"

inductive Child where | head | tail
inductive ConsArm : Answer → Type where
  | constant (v : k.payload) : ConsArm k
  | recur (which : Child) : ConsArm k
  | addChild (n : UInt32) (which : Child) : ConsArm .word

structure Borrowed (k : Answer) where
  nilArm : k.payload
  boolArm : k.payload
  numArm : k.payload
  symArm : k.payload
  consArm : ConsArm k

/-- Match on &Dat and reborrow a child in the recursive call. Constant
branches can return immediately, independently of the size of the tree. -/
def Borrowed.eval (p : Borrowed k) : HostDatum → k.payload
  | .nil => p.nilArm
  | .boolean _ => p.boolArm
  | .word _ => p.numArm
  | .symbol _ => p.symArm
  | .cons h t => match p.consArm with
    | .constant v => v
    | .recur .head => p.eval h | .recur .tail => p.eval t
    | .addChild n .head => n + p.eval h | .addChild n .tail => n + p.eval t

private def childSlot : Child → String | .head => "x4" | .tail => "x5"
private def consText (label : Nat) : ConsArm k → String
  | .constant (k := t) v => literal t v
  | .recur c => s!"g{label}(&*{childSlot c})"
  | .addChild n c => s!"add32({n}u32, g{label}(&*{childSlot c}))"

def Borrowed.render (p : Borrowed k) (label temp : Nat) : String := Id.run do
  let slot (n : Nat) := s!"tmp{temp+n}"
  let atom (kind : String) (i : Nat) (result : k.payload) :=
    "    Dat::" ++ kind ++ "(" ++ slot i ++ ") => { let x" ++ toString i ++ " = *" ++ slot i ++ "; " ++ literal k result ++ " },\n"
  return "\nfn g" ++ toString label ++ "(x0: &Dat) -> " ++ k.rust ++ " {\n    { let " ++ slot 0 ++
    ": &Dat = &*x0; match " ++ slot 0 ++ " {\n    Dat::Nil => { " ++ literal k p.nilArm ++ " },\n" ++
    atom "Bool" 1 p.boolArm ++ atom "Num" 2 p.numArm ++ atom "Sym" 3 p.symArm ++
    "    Dat::Cons(" ++ slot 4 ++ ", " ++ slot 5 ++ ") => { let x4: &Dat = " ++ slot 4 ++
    ".as_ref(); let x5: &Dat = " ++ slot 5 ++ ".as_ref(); " ++ consText label p.consArm ++ " },\n} }\n}\n"

def tag : Borrowed .bit := ⟨false,false,false,false,.constant true⟩
def spine : Borrowed .word := ⟨0,0,0,0,.addChild 1 .tail⟩
def singleton : RustDatum := .cons (.symbol (.variable .symbol 0)) .nil

def symbolEnv (s : String) : Valuation
  | .symbol, _ => s | .word, _ => 0 | .bit, _ => false | .unit, _ => ()

private def singletonText := "\nfn g2(x0: Sym) -> Dat {\n    " ++ singleton.render id ++ "\n}\n"

/-- Identifiers follow original declaration order, while emitted definitions
follow alphabetical order. The pattern temporaries share the emitter's counter. -/
def rustText := (include_str "scalar-prelude.rs") ++ tag.render 0 0 ++ singletonText ++ spine.render 1 6

def accepts (source emitted : String) : Bool :=
  source == Risp.Core.Library.source && emitted == rustText

private theorem tag_value (d : HostDatum) : tag.eval d = outerCons d := by
  cases d <;> rfl

private theorem spine_value (d : HostDatum) : spine.eval d = UInt32.ofNat (tailCount d) := by
  induction d with
  | cons h t _ ih =>
    change 1 + spine.eval t = UInt32.ofNat (1 + tailCount t)
    rw [ih,UInt32.ofNat_add]
    rfl
  | _ => rfl

def agrees (m : Risp.Core.Module) (label : String) (args : List Input) (target : Input) :=
  ∃ v, Returns m label args v ∧ Risp.Host.encode v = some target

/-- Exact file validation relates every portable library input to its source
host call, including interface checks and both callee and caller cleanup. -/
theorem checked_library (accepted : accepts source bytes = true) :
    (Risp.Core.Source.prepare source.toUTF8).map Risp.Core.Source.Certificate.image = .ok image ∧
    bytes = rustText ∧
    (∀ d : HostDatum, d.valid = true →
      agrees image "is-cons" [.datum d] (.boolean (tag.eval d)) ∧
      agrees image "spine" [.datum d] (.word (spine.eval d))) ∧
    (∀ s : String, Risp.CallMachine.validSymbol s = true →
      agrees image "singleton-symbol" [.symbol s] (.datum (singleton.eval (symbolEnv s)))) := by
  obtain ⟨hs,hb⟩ := Bool.and_eq_true_iff.mp accepted
  have src : source = Risp.Core.Library.source := eq_of_beq hs
  refine ⟨src ▸ Risp.Core.Library.source_image,eq_of_beq hb,?_,?_⟩
  · intro d valid
    exact ⟨⟨_,Risp.Core.Library.tag_host d valid,by rw [tag_value]; rfl⟩,
      ⟨_,Risp.Core.Library.spine_host d valid,by rw [spine_value]; rfl⟩⟩
  · intro s valid
    exact ⟨_,Risp.Core.Library.singleton_host s valid,rfl⟩

#print axioms checked_library
end Risp.Compiler.Library
