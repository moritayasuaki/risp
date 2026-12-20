import HandlerBlockPop
import HandlerRunDecode
import HandlerSectionSize

/-!
Expose boundary runs and replace each constant block by one letter.
The forward direction uses actual run lengths. On the way back only
equal explicit run sums must stay equal. The binary carry lemma supplies
short representatives, independent of the original solution lengths.
-/
namespace Risp.HandlerGroup.Recompress

namespace Block

private def width (n : Nat) := if n = 0 then 1 else n
private theorem pos (n : Nat) : 0 < width n := by unfold width; split <;> omega

private def tag (xs : List Nat) : List Tag :=
  if xs = [] then [] else [(xs.head?.getD 0, xs.length)]

private theorem size (xs : List Nat) : (tag xs).length ≤ 1 := by
  unfold tag
  split <;> simp

private theorem tag_ok {xs : List Nat}
    (h : xs = List.replicate xs.length (xs.head?.getD 0)) :
    (tag xs).flatMap (repeatTag width) = xs := by
  unfold tag
  split
  · subst xs
    rfl
  · rename_i ne
    simpa [repeatTag, width, ne] using h.symm

variable {f : Valuation} (pop : ∀ i, BlockPop (f i))

private def plan : Plan Tag where
  letter a := (a,0)
  lo i := tag (pop i).lo
  hi i := tag (pop i).hi
  live i := (pop i).mid != []
  size _ := Nat.add_le_add (size _) (size _)

private theorem forward : (plan pop).Forward (repeatTag width) blocks f
    (fun i => blocks (pop i).mid) where
  lit := fun _ => rfl
  drop := by
    intro i dead
    simp only [plan, bne_eq_false_iff_eq] at dead
    simpa only [plan,tag_ok (pop i).front,tag_ok (pop i).back,dead,
      List.append_nil] using (pop i).parts.symm
  keep := by
    intro i live
    simp only [plan,bne_iff_ne] at live
    simpa only [plan,tag_ok (pop i).front,tag_ok (pop i).back] using (pop i).clear live

private def out (l : List Tag) := blocks (l.flatMap (repeatTag width))

private theorem short_out (l : List Tag) : (out l).length ≤ l.length := by
  rw [out, blocks_group width l pos, List.length_map]
  exact groups_length l

end Block

open Block

def stretch (n : Nat) := (n+1) * linearBound (n*n) n

theorem block_step {s : System} {n d : Nat} (size : mass s + 2 * variables s ≤ n)
    (sat : Has s (d+1)) :
    ∃ t, Clean t ∧ t.length = s.length ∧ variables t ≤ variables s ∧
      mass t ≤ mass s + 2 * variables s ∧ Has t d ∧
      ∀ b, Has t b → Has s (stretch n * (b+2)) := by
  obtain ⟨f,model,short⟩ := sat
  let pop (i : Nat) := Classical.choice (block_pop (f i))
  let p := plan pop
  refine ⟨change (p.transform out) s, p.clean out s (fun l => blocks_diff _),
    List.length_map _, p.vars_le out s, p.mass_le out s short_out,
    ⟨_,(forward pop).models model,?_⟩, ?_⟩
  · intro i
    exact Nat.le_trans (blocks_len _) ((pop i).shorter d (short i))
  intro b hb
  obtain ⟨z,hz,sz⟩ := hb
  obtain ⟨g,D,one,vg,vd,decode⟩ := run_decode pos rfl _ (Nat.le_trans (p.buf_le s) size)
  have literals : ∀ a, repeatTag g (p.letter a) = [a] := by
    intro a
    simp [p,plan,repeatTag,one]
  have boundG : ∀ a, (repeatTag g a).length ≤ stretch n := by
    intro a
    rw [repeatTag,List.length_replicate,stretch,Nat.succ_mul]
    exact Nat.le_trans (vg _) (Nat.le_add_left ..)
  have boundD : ∀ a, (D a).length ≤ stretch n := by
    intro a
    rw [stretch,Nat.succ_mul]
    exact Nat.le_trans (vd _) (Nat.le_add_right ..)
  exact ⟨_, Plan.backward literals decode hz, Plan.restore_size D boundG boundD sz⟩

#print axioms block_step
end Risp.HandlerGroup.Recompress
