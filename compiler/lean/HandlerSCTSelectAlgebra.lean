import HandlerSCTSelectProgram
import HandlerSCTSelectStack

/-! Framing for typed polynomial transductions. Tuple composition runs
each branch of the producer with its own private work stacks. -/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Machine
open SingleTime

variable {I J : Type} {x y z : I → Bits}

theorem Can.left (a : Can x (fun i => frame (y i) (z i))) : Can x y := by
  obtain ⟨c,p,h⟩ := Stack.fst
  exact a.thenDo ⟨c,p,fun _ => h _ _⟩

theorem Can.right (a : Can x (fun i => frame (y i) (z i))) : Can x z := by
  obtain ⟨c,p,h⟩ := Stack.snd
  exact a.thenDo ⟨c,p,fun _ => h _ _⟩

theorem Can.swap (a : Can x (fun i => frame (y i) (z i))) :
    Can x (fun i => frame (z i) (y i)) := by
  refine a.thenDo ⟨Stack.exchange,.mul (.num 12) .arg,fun i => ⟨_,Stack.exchange_run _ _,?_⟩⟩
  change _ ≤ 12*(Stack.pair (y i) (z i)).length
  rw [Stack.pair_length]
  omega

theorem Can.parallel (a : Can x y) (w : I → Bits) :
    Can (fun i => frame (w i) (x i)) (fun i => frame (w i) (y i)) := by
  obtain ⟨c,p,h⟩ := a
  obtain ⟨d,q,g⟩ := Stack.lift c
  refine ⟨d,.comp q (.add .arg p),fun i => ?_⟩
  obtain ⟨t,r,le⟩ := h i
  obtain ⟨u,z,b⟩ := g (w i) (x i) (y i) t r
  refine ⟨_,z,Nat.le_trans b (q.mono ?_)⟩
  have e : (w i).length + (x i).length ≤ (Stack.pair (w i) (x i)).length := by
    rw [Stack.pair_length]; omega
  exact Nat.add_le_add e (Nat.le_trans le (p.mono (Nat.le_trans (Nat.le_add_left ..) e)))

theorem Can.pair (a : Can x y) (b : Can x z) : Can x (fun i => frame (y i) (z i)) := by
  obtain ⟨c,p,h⟩ := Stack.dup
  have dup : Can x (fun i => frame (x i) (x i)) := ⟨c,p,fun _ => h _⟩
  exact (dup.thenDo (a.parallel x)).swap.thenDo (b.parallel y)

theorem Can.append (a : Can x y) (b : Can x z) : Can x (fun i => y i ++ z i) := by
  obtain ⟨c,p,h⟩ := Stack.join
  exact (a.pair b).thenDo ⟨c,p,fun _ => h _ _⟩

theorem Can.flag {b : I → Bool} (a : Can x (fun i => [b i]))
    (yes : Can (fun i : {i // b i = true} => x i) (fun i => z i))
    (no : Can (fun i : {i // b i = false} => x i) (fun i => z i)) : Can x z := by
  apply (a.append (Can.id x)).thenDo
  apply Can.test (some true)
  · let j : {i // ([b i] ++ x i).head? = some true} → {i // b i = true} :=
      fun i => ⟨i,by simpa using i.property⟩
    exact (Can.id _).pop.thenDo (yes.reindex j)
  let j : {i // ([b i] ++ x i).head? ≠ some true} → {i // b i = false} :=
    fun i => ⟨i,by simpa using i.property⟩
  exact (Can.id _).pop.thenDo (no.reindex j)

theorem Can.empty (a : Can x y) : Can x (fun i => [(y i).isEmpty]) := by
  apply a.thenDo
  apply Can.test none
  · exact (Can.const _ [true]).eq fun i => by simp [List.head?_eq_none_iff.mp i.property]
  exact (Can.const _ [false]).eq fun i => by
    have t := i.property
    cases e : y i <;> simp [e] at t ⊢


class Wire (α : Type) where
  bits : α → Bits
export Wire (bits)

instance : Wire Bool := ⟨fun b => [b]⟩
instance : Wire Nat := ⟨fun n => List.replicate n true⟩
instance [Wire α] [Wire β] : Wire (α × β) := ⟨fun p => frame (bits p.1) (bits p.2)⟩
instance [Wire α] : Wire (List α) := ⟨fun l => pack (l.map bits)⟩
instance [Wire α] : Wire (Option α) := ⟨fun | none => [] | some a => true::bits a⟩

variable {α β γ : Type} [Wire α] [Wire β] [Wire γ] {f : I → α} {g : I → β}

def Build (x : I → Bits) (f : I → α) := Can x (fun i => bits (f i))
def Fast (f : α → β) := Build (bits (α := α)) f

@[simp] theorem bits_nat (n : Nat) : (bits n).length = n := List.length_replicate
@[simp] theorem bits_bool (b : Bool) : bits b = [b] := rfl
@[simp] theorem bits_cons (a : α) (as : List α) :
    bits (a::as) = frame (bits a) (bits as) := rfl
@[simp] theorem bits_pair (a : α) (b : β) : bits (a,b) = frame (bits a) (bits b) := rfl
@[simp] theorem bits_nil : bits ([] : List α) = [] := rfl
@[simp] theorem frame_length (a b : Bits) : (frame a b).length = 2*a.length + 1 + b.length :=
  Stack.pair_length a b

theorem Build.raw (a : Build x f) : Can x (fun i => bits (f i)) := a
theorem Build.read (f : I → α) : Build (fun i => bits (f i)) f := Can.id _
theorem Build.const (x : I → Bits) (v : α) : Build x (fun _ => v) := Can.const _ _
theorem Build.eq {u : I → α} (a : Build x f) (e : ∀ i, f i = u i) : Build x u := funext e ▸ a
theorem Build.reindex (a : Build x f) (k : J → I) : Build (fun j => x (k j)) (fun j => f (k j)) :=
  a.raw.reindex k
theorem Build.size (a : Build x f) : Small x (fun i => (bits (f i)).length) := a.raw.size
theorem Build.pair (a : Build x f) (b : Build x g) : Build x (fun i => (f i,g i)) :=
  a.raw.pair b.raw
theorem Build.fst {u : I → α × β} (a : Build x u) : Build x (fun i => (u i).1) :=
  Can.left (z := fun i => bits (u i).2) a.raw
theorem Build.snd {u : I → α × β} (a : Build x u) : Build x (fun i => (u i).2) :=
  Can.right (y := fun i => bits (u i).1) a.raw
theorem Build.via (a : Build x f) (b : Build (fun i => bits (f i)) g) : Build x g :=
  a.raw.thenDo b.raw
theorem Build.mapFn (a : Build x f) {u : α → β} (b : Fast u) : Build x (fun i => u (f i)) :=
  a.via (Build.reindex b f)
theorem Build.cond {b : I → Bool} {t : I → α} (p : Build x b) (l : Build x f) (r : Build x t) :
    Build x (fun i => if b i then f i else t i) := by
  apply Can.flag (b := b) p.raw
  · exact (l.raw.reindex Subtype.val).eq (fun i => by simp [i.property])
  exact (r.raw.reindex Subtype.val).eq (fun i => by simp [i.property])
theorem Build.branch {b : I → Bool} (p : Build x b)
    (yes : Build (fun i : {i // b i = true} => x i) (fun i => f i))
    (no : Build (fun i : {i // b i = false} => x i) (fun i => f i)) : Build x f :=
  Can.flag (b := b) p.raw yes.raw no.raw
theorem Build.cons {l : I → List α} (a : Build x f) (b : Build x l) :
    Build x (fun i => f i :: l i) := a.raw.pair b.raw

end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Machine
