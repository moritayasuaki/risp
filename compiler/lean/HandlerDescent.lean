import HandlerGroupSemantics

/-!
Call descent on symbolic instances. A function's first visit consumes
its name from the finite module. Re-entry must decrease the number
of unchanged non-counter arguments or the local structural rank.
Sibling invocations inherit their parent's state.
-/
namespace Risp.HandlerGroup.Descent
open IOCompiler (Val)

/-- A countdown need not be the first parameter. -/
private def counter : List Val → Nat
  | [] => 0
  | .word n :: _ => n.toNat
  | _ :: rest => counter rest

private def captures : Val → Nat
  | .closed f v => captures f + captures v + 1
  | .pair x y => captures x + captures y
  | _ => 0

private structure Frame where
  name : String
  stable : List Nat
  current : List Val

/-- A phase flag or string can change once before a counter starts
decreasing. A changed position is permanently removed on this path,
even if it later returns to the original value. A counter change
alone must never buy a step across U32 wraparound. -/
private def positions (args : List Val) : List Nat :=
  args.zipIdx.filterMap fun
    | (.word _, _) => none
    | (_, i) => some i

private def update (frame : Frame) (args : List Val) : Frame :=
  { frame with
    current := args
    stable := frame.stable.filter fun i => frame.current[i]? == args[i]?}

structure Path where
  private unseen : List String
  private active : List Frame

def start (m : Module) : Path := ⟨m.functions.map (·.name), []⟩

def enter (p : Path) (name : String) (args : List Val) : Path :=
  if name ∈ p.unseen then
    ⟨p.unseen.erase name, ⟨name,positions args,args⟩ :: p.active⟩
  else
    ⟨p.unseen, p.active.map (fun frame =>
      if frame.name == name then update frame args else frame)⟩

abbrev Score := Nat × Nat × Nat × Nat

/-- A named builder can count down while it grows a callback chain.
A lifted callback peels off a closure even when a captured label rises.
Only one frame changes on re-entry, so the sums preserve that priority. -/
private def measures (f : Frame) : Nat × Nat :=
  let n := counter f.current
  let size := (f.current.map captures).sum
  if f.name.startsWith "#closure" then (size, n) else (n, size)

def score (p : Path) : Score :=
  let ranks := p.active.map measures
  (p.unseen.length, (p.active.map fun f => f.stable.length).sum,
    (ranks.map Prod.fst).sum, (ranks.map Prod.snd).sum)

abbrev Lex : Score → Score → Prop :=
  Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·)))

abbrev Earlier (q p : Path) := Lex (score q) (score p)

theorem wf : WellFounded Earlier :=
  InvImage.wf score (WellFoundedRelation.wf (α := Score))

/-- Each recursive call is available only on a predecessor. A failed
comparison leaves an explicit obstruction for the symbolic inspector. -/
def unfold (body : HandlerRecursion.Calls Instance → HandlerRecursion.Calls Instance) :
    Path → Nat → HandlerRecursion.Calls Instance :=
  wf.fix fun p rec level i n =>
    let q := enter p i.1.1 i.2
    if h : Earlier q p then
      .ask (.sleepMs 0) (fun _ => body (rec q h (level+1)) i n) (some (level+1))
    else .cutoff

theorem unfold_eq (body : HandlerRecursion.Calls Instance → HandlerRecursion.Calls Instance)
    (p : Path) (level : Nat) (i : Instance) (n : Nat) :
    unfold body p level i n =
      let q := enter p i.1.1 i.2
      if Earlier q p then
        .ask (.sleepMs 0) (fun _ => body (unfold body q (level+1)) i n) (some (level+1))
      else .cutoff := by
  unfold unfold
  rw [WellFounded.fix_eq]
  dsimp only
  split <;> simp_all

#print axioms wf
#print axioms unfold_eq
end Risp.HandlerGroup.Descent
