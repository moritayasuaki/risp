import HandlerStringWord

/-!
A repeated block may contain arbitrarily many read variables, including
ones that evaluate to the empty string. Equality of two positive powers
with the same exponent implies equal block lengths and equal first blocks.
-/
namespace Risp.HandlerGroup.Strings

private def copies (n : Nat) (xs : List α) : List α := (List.replicate n xs).flatten

private theorem copies_length (n : Nat) (xs : List α) :
    (copies n xs).length = n * xs.length := by
  induction n <;> simp_all [copies, List.replicate_succ, Nat.succ_mul, Nat.add_comm]

private theorem eval_copies (w : World) (n : Nat) (xs : Word) :
    eval w (copies n xs) = copies n (eval w xs) := by
  induction n <;> simp_all [copies, List.replicate_succ, eval]

private theorem copies_inj {n : Nat} (pos : 0 < n) {xs ys : List α} :
    copies n xs = copies n ys ↔ xs = ys := by
  refine ⟨fun same => ?_, congrArg (copies n)⟩
  have len := congrArg List.length same
  rw [copies_length, copies_length] at len
  have equal := Nat.eq_of_mul_eq_mul_left pos len
  cases n with
  | zero => contradiction
  | succ n =>
    simp only [copies, List.replicate_succ, List.flatten_cons] at same
    exact List.append_inj_left same equal

private structure Power where
  n : Nat
  left : Word
  right : Word

/-- Try larger common divisors first. For exponent k only one candidate
block on each side is possible. An empty side admits every exponent. -/
private def search (a b : Word) (la lb g : Nat) : Nat → Power
  | 0 => ⟨1,a,b⟩
  | n+1 =>
    let k := n+2
    if g % k == 0 then
      let x := a.take (la / k)
      let y := b.take (lb / k)
      if copies k x == a && copies k y == b then ⟨k,x,y⟩
      else search a b la lb g n
    else search a b la lb g n

private def factor (a b : Word) : Power :=
  let la := a.length
  let lb := b.length
  let g := Nat.gcd la lb
  search a b la lb g (g-1)

private theorem factor_spec (a b : Word) :
    let p := factor a b
    0 < p.n ∧ copies p.n p.left = a ∧ copies p.n p.right = b := by
  unfold factor
  dsimp only
  generalize Nat.gcd a.length b.length = g
  generalize g-1 = n
  induction n with
  | zero => simp [search, copies, List.replicate_succ]
  | succ n ih =>
    rw [search]
    dsimp only
    split
    · split
      · rename_i hit
        exact ⟨Nat.succ_pos _, by simpa using hit⟩
      · exact ih
    · exact ih

/-- Reduce a comparison of two exact powers to a comparison of blocks. -/
def roots (a b : Word) : Word × Word :=
  let p := factor a b
  (p.left,p.right)

theorem roots_sound (w : World) (a b : Word) :
    eval w (roots a b).1 = eval w (roots a b).2 ↔ eval w a = eval w b := by
  obtain ⟨pos,left,right⟩ := factor_spec a b
  have h := copies_inj pos (xs := eval w (factor a b).left) (ys := eval w (factor a b).right)
  rw [← eval_copies, ← eval_copies, left, right] at h
  exact h.symm

private def checkLiteral (pattern : Word) (s : List Char) : Bool :=
  let k := (factor pattern []).n
  if k == 1 then true else copies k (s.take (s.length / k)) == s

private theorem checkLiteral_of_eq {w : World} {a : Word} {s : List Char}
    (h : eval w a = s) : checkLiteral a s = true := by
  obtain ⟨pos,left,_⟩ := factor_spec a []
  have repeated := congrArg (eval w) left
  rw [eval_copies, h] at repeated
  let xs := eval w (factor a []).left
  have first : (copies (factor a []).n xs).take xs.length = xs := by
    cases e : (factor a []).n with
    | zero =>
      rw [e] at pos
      contradiction
    | succ n => simp [copies, List.replicate_succ]
  dsimp only [checkLiteral]
  rw [← repeated, copies_length, Nat.mul_div_cancel_left _ pos, first]
  simp [xs]

/-- If one side is a literal it must have every power witnessed on the
other side. This can also reject nonperiodic literals of the right length. -/
def powerCompatible (a b : Word) : Bool :=
  if b.all fixedPart then checkLiteral a (eval [] b)
  else if a.all fixedPart then checkLiteral b (eval [] a)
  else true

theorem powerCompatible_of_eq {w : World} {a b : Word} (h : eval w a = eval w b) :
    powerCompatible a b = true := by
  unfold powerCompatible
  split
  · rename_i fixed
    exact checkLiteral_of_eq (h.trans (fixed_eval w fixed))
  · split
    · rename_i fixed
      exact checkLiteral_of_eq (h.symm.trans (fixed_eval w fixed))
    · rfl

#print axioms roots_sound
#print axioms powerCompatible_of_eq
end Risp.HandlerGroup.Strings
