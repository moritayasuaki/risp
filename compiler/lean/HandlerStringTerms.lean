import HandlerEquations
import HandlerStringSearch
import HandlerStringPowers
import HandlerStringBalance
import HandlerStringRotation

/-! Symbolic strings for the termination checker. A character is encoded
as a tag followed by the original character. A variable is a unary index
followed by a terminator. Literal text can contain every tag character. -/
namespace Risp.HandlerGroup.Strings
private def putIndex : Nat → List Char → List Char
  | 0, rest => 'x' :: rest
  | n+1, rest => 'v' :: putIndex n rest

private def encode : List Part → List Char
  | [] => []
  | .text c :: ts => 'l' :: c :: encode ts
  | .var i :: ts => putIndex i (encode ts)

private def parse (i : Nat) : List Char → List Part
  | [] => []
  | 'l' :: c :: cs => .text c :: parse 0 cs
  | 'v' :: cs => parse (i + 1) cs
  | _ :: cs => .var i :: parse 0 cs

private theorem parse_index (i n : Nat) (cs : List Char) :
    parse i (putIndex n cs) = .var (i+n) :: parse 0 cs := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [putIndex, parse, ih]
    rw [Nat.add_assoc, Nat.add_comm 1 n]

private theorem parse_encode (ts : List Part) : parse 0 (encode ts) = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    cases t with
    | text c => rw [encode, parse, ih]
    | var i => rw [encode, parse_index, Nat.zero_add, ih]

private def pack (ts : List Part) := String.ofList (encode ts)
private def unpack (s : String) := parse 0 s.toList

@[simp] private theorem unpack_pack (ts : List Part) : unpack (pack ts) = ts := by
  simp [pack, unpack, parse_encode]

def literal (s : String) : String := pack (s.toList.map Part.text)
def variableText (n : Nat) : String := pack [.var n]
def join (x y : String) : String := pack (unpack x ++ unpack y)

def value (w : World) (t : String) : String := String.ofList (eval w (unpack t))

private theorem eval_text (w : World) (cs : List Char) :
    eval w (cs.map Part.text) = cs := by
  induction cs <;> simp_all [eval, chars]

@[simp] theorem value_literal (w : World) (s : String) : value w (literal s) = s := by
  simp [value, literal, eval_text]

@[simp] theorem value_join (w : World) (x y : String) :
    value w (join x y) = value w x ++ value w y := by
  simp [value, join, eval]

@[simp] theorem value_variableText (w : World) (n : Nat) :
    value w (variableText n) = w[n]?.getD "" := by
  simp [value, variableText, eval, chars]

abbrev Facts := List (String × String × Bool)
def Holds (w : World) (fs : Facts) :=
  ∀ f ∈ fs, (value w f.1 == value w f.2.1) = f.2.2

private def strip : Word → Word → Word × Word
  | x :: xs, y :: ys => if x == y then strip xs ys else (x :: xs, y :: ys)
  | xs, ys => (xs,ys)

private theorem strip_parts (a b : Word) :
    ∃ p, a = p ++ (strip a b).1 ∧ b = p ++ (strip a b).2 := by
  induction a generalizing b with
  | nil => exact ⟨[],rfl,rfl⟩
  | cons x xs ih =>
    cases b with
    | nil => exact ⟨[],rfl,rfl⟩
    | cons y ys =>
      rw [strip]
      split
      · rename_i h
        obtain ⟨p,hx,hy⟩ := ih ys
        exact ⟨x::p, congrArg (x :: ·) hx, by rw [eq_of_beq h]; exact congrArg (y :: ·) hy⟩
      · exact ⟨[],rfl,rfl⟩

/-- Cancel a common symbolic prefix and suffix, including whole variables.
No restriction on the length or contents of a variable is required. -/
private def cancel (a b : Word) : Word × Word :=
  let (x,y) := strip a b
  let (x',y') := strip x.reverse y.reverse
  (x'.reverse,y'.reverse)

private theorem cancel_sound (w : World) (a b : Word) :
    eval w (cancel a b).1 = eval w (cancel a b).2 ↔ eval w a = eval w b := by
  obtain ⟨p,ha,hb⟩ := strip_parts a b
  unfold cancel
  generalize strip a b = pair at *
  obtain ⟨x,y⟩ := pair
  simp only
  obtain ⟨s,hx,hy⟩ := strip_parts x.reverse y.reverse
  generalize strip x.reverse y.reverse = rest at *
  replace hx := congrArg List.reverse hx
  replace hy := congrArg List.reverse hy
  simp only [List.reverse_reverse, List.reverse_append] at hx hy
  simp only [ha, hb, hx, hy, eval, List.flatMap_append, List.append_right_inj, List.append_left_inj]

private def noText (xs : Word) : Bool := xs.all fun
  | .var _ => true
  | .text _ => false

private def compatible : Word → Word → Bool
  | [], ys => noText ys
  | xs, [] => noText xs
  | .text x :: _, .text y :: _ => x == y
  | _, _ => true

private theorem noText_of_empty (f : Part → List Char) (text : ∀ c, f (.text c) = [c])
    (xs : Word) (h : xs.flatMap f = []) : noText xs = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | text c => simp [text] at h
    | var i =>
      simp only [List.flatMap_cons, List.append_eq_nil_iff] at h
      exact ih h.2

private theorem compatible_of_eq (f : Part → List Char) (text : ∀ c, f (.text c) = [c])
    (xs ys : Word) (h : xs.flatMap f = ys.flatMap f) : compatible xs ys = true := by
  cases xs with
  | nil => exact noText_of_empty f text ys h.symm
  | cons x xs =>
    cases ys with
    | nil => exact noText_of_empty f text _ h
    | cons y ys =>
      cases x <;> cases y <;> try rfl
      simp only [List.flatMap_cons, text, List.cons_append, List.nil_append, List.cons.injEq] at h
      exact beq_iff_eq.mpr h.1

private theorem eval_rev (w : World) (xs : Word) :
    xs.reverse.flatMap (fun p => (chars w p).reverse) = (eval w xs).reverse := by
  induction xs <;> simp_all [eval]

/-- Factor before cancellation so that (x a)^n = (x b)^n reduces
to a = b. Factor again for powers exposed by a common context. -/
private def normalize (t : Test) : Test :=
  let (a,b) := roots t.1 t.2.1
  let (x,y) := cancel a b
  let (u,v) := roots x y
  (u,v,t.2.2)

private theorem normalize_sound {w : World} {t : Test} (h : Consistent w t) :
    Consistent w (normalize t) := by
  simp only [Consistent, normalize, roots_sound, cancel_sound]
  exact h

private def possible (t : Test) : Bool :=
  let x := t.1
  let y := t.2.1
  if t.2.2 then
    compatible x y && compatible x.reverse y.reverse && balanced x y &&
      powerCompatible x y && rotationCompatible x y
  else x != y

private theorem possible_sound {w : World} {t : Test} (h : Consistent w t) : possible t = true := by
  dsimp only [possible]
  split
  · rename_i yes
    have same := h.mpr yes
    simp only [Bool.and_eq_true]
    refine ⟨⟨⟨⟨compatible_of_eq (chars w) (fun _ => rfl) _ _ same, ?_⟩,
      balanced_of_eq same⟩, powerCompatible_of_eq same⟩, rotationCompatible_of_eq same⟩
    apply compatible_of_eq (fun p => (chars w p).reverse) (fun _ => rfl)
    rw [eval_rev, eval_rev, same]
  · rename_i no
    exact bne_iff_ne.mpr fun same => no (h.mp (congrArg (eval w) same))

private def ground (xs : Word) : Bool := xs.all fixedPart

private def renameWord (a b x : Word) : Word :=
  if ground a then (if x == b then a else x) else (if x == a then b else x)

private theorem renameWord_sound {w : World} {a b : Word} (h : eval w a = eval w b)
    (x : Word) : eval w (renameWord a b x) = eval w x := by
  unfold renameWord
  split <;> split <;> simp_all

/-- If a concatenation is empty, every part denotes the empty string.
Delete all occurrences of those parts in the remaining comparisons. -/
private def eraseEmpty (xs z : Word) : Word :=
  z.flatMap fun a => if a ∈ xs then [] else [a]

private theorem eraseEmpty_sound {w : World} {xs : Word}
    (h : eval w xs = []) (z : Word) : eval w (eraseEmpty xs z) = eval w z := by
  have empty := List.flatMap_eq_nil_iff.mp h
  induction z with
  | nil => rfl
  | cons a z ih =>
    unfold eval eraseEmpty at *
    rw [List.flatMap_cons, List.flatMap_append, ih, List.flatMap_cons (x := a)]
    split
    · rename_i mem
      rw [empty a mem]
      rfl
    · simp

private def pending (t : Test) := t.2.2 && t.1 != t.2.1

private theorem pending_eq {w : World} {t : Test} (h : Consistent w t)
    (yes : pending t) : eval w t.1 = eval w t.2.1 :=
  h.mpr (Bool.and_eq_true_iff.mp yes).1

private def distinct (ts : List Test) :=
  ts.all fun t => t.2.2 || t.1 != t.2.1

private theorem distinct_of_sat {w : World} {ts : List Test}
    (h : Satisfies w ts) : distinct ts = true := by
  apply List.all_eq_true.mpr
  intro t ht
  by_cases eq : t.1 = t.2.1
  · simp [(h t ht).mp (congrArg (eval w) eq)]
  · simp [eq]

/-- Use equalities between *whole* words to check for contradictions
before splitting. The original equations stay available for splitting. -/
private def aliases : Nat → List Test → Bool
  | 0, ts => distinct ts
  | n+1, ts =>
    match ts.find? pending with
    | none => distinct ts
    | some t => aliases n (ts.map (rewriteTest (renameWord t.1 t.2.1)))

private theorem aliases_sound {w : World} {ts : List Test}
    (h : Satisfies w ts) (n : Nat) : aliases n ts = true := by
  induction n generalizing w ts with
  | zero => exact distinct_of_sat h
  | succ n ih =>
    rw [aliases]
    split
    · exact distinct_of_sat h
    · rename_i t hit
      have eq := pending_eq (h t (List.mem_of_find?_eq_some hit)) (List.find?_some hit)
      have r : Realizable w (renameWord t.1 t.2.1) := ⟨w,renameWord_sound eq⟩
      obtain ⟨z,hz⟩ := r.transport h
      exact ih hz

/-- Acyclic substitutions may have a compound right side. Avoid
expanding equations like x = y x y, which instead require a split. -/
private def assignment : Word → Word → Option Rewrite
  | [], y => some (eraseEmpty y)
  | x, [] => some (eraseEmpty x)
  | [.var i], y => if .var i ∈ y then none else some (substVar i y)
  | x, [.var i] => if .var i ∈ x then none else some (substVar i x)
  | .var i :: xs, .var j :: ys =>
    if aligned i j xs ys then some (substVar i [.var j]) else none
  | _, _ => none

private theorem assignment_sound {w : World} {a b : Word} {f : Rewrite}
    (h : eval w a = eval w b) (hit : assignment a b = some f) : Realizable w f := by
  unfold assignment at hit
  split at hit
  · cases hit
    exact ⟨w,eraseEmpty_sound h.symm⟩
  · cases hit
    exact ⟨w,eraseEmpty_sound h⟩
  · split at hit
    · contradiction
    · cases hit
      exact ⟨w,substVar_sound h⟩
  · split at hit
    · contradiction
    · cases hit
      exact ⟨w,substVar_sound h.symm⟩
  · split at hit
    · rename_i align
      cases hit
      exact ⟨w,substVar_sound (aligned_eq h align)⟩
    · contradiction
  · contradiction

private def choose (ts : List Test) : Option Test :=
  let eqs := ts.filter pending
  match eqs.find? (fun t => (assignment t.1 t.2.1).isSome) with
  | some t => some t
  | none =>
    match eqs.find? (fun t => ground t.1 || ground t.2.1) with
    | some t => some t
    | none => eqs.head?

private theorem chosen_eq {w : World} {ts : List Test} {t : Test}
    (h : Satisfies w ts) (hit : choose ts = some t) : eval w t.1 = eval w t.2.1 := by
  have mem : t ∈ ts.filter pending := by
    dsimp only [choose] at hit
    split at hit
    · cases hit
      exact List.mem_of_find?_eq_some (by assumption)
    · split at hit
      · cases hit
        exact List.mem_of_find?_eq_some (by assumption)
      · exact List.mem_of_mem_head? hit
  obtain ⟨ht,yes⟩ := List.mem_filter.mp mem
  exact pending_eq (h t ht) yes

private def small (space : Nat) (ts : List Test) : Bool :=
  decide ((ts.map fun t => 1 + t.1.length + t.2.1.length).sum ≤ space)

/-- When a letter split consumes the first character on a non-ground
equation, the residual assignment is strictly smaller. Only such edges
extend the trail. Other steps start a fresh trail. -/
private def track (t : Test) : Bool :=
  letterSplit t.1 t.2.1 && !(ground t.1 || ground t.2.1)

private abbrev Trail := List (List Test)

private def Earlier (seen : Trail) (w : World) :=
  ∀ ts ∈ seen, ∀ z, Satisfies z ts → cost w < cost z

private theorem fresh (w : World) : Earlier [] w := by
  intro _ h
  cases h

private theorem minimal {ts : List Test} {w : World} (h : Satisfies w ts) :
    ∃ z, Satisfies z ts ∧ ∀ y, Satisfies y ts → cost z ≤ cost y := by
  classical
  by_cases least : ∀ y, Satisfies y ts → cost w ≤ cost y
  · exact ⟨w,h,least⟩
  · have better : ∃ y, Satisfies y ts ∧ cost y < cost w := by
      apply Classical.byContradiction
      intro bad
      exact least fun y hy => Nat.le_of_not_lt fun lt => bad ⟨y,hy,lt⟩
    obtain ⟨y,hy,lt⟩ := better
    exact minimal hy
termination_by cost w

private theorem alternatives {ts : List Test} {w : World} {t : Test} {l r : Rewrite}
    {seen : Trail} (sat : Satisfies w ts) (least : ∀ z, Satisfies z ts → cost w ≤ cost z)
    (prior : Earlier seen w) (eq : eval w t.1 = eval w t.2.1)
    (fork : branch t.1 t.2.1 = some (l,r)) :
    (∃ z, Satisfies z (ts.map (rewriteTest l))) ∨
    ∃ z, Satisfies z (ts.map (rewriteTest r)) ∧
      Earlier (if track t then ts :: seen else []) z := by
  split
  · rename_i keep
    rcases branch_progress eq fork (Bool.and_eq_true_iff.mp keep).1 with hl | hr
    · exact .inl (hl.transport sat)
    · obtain ⟨z,lt,hz⟩ := hr.transport sat
      refine .inr ⟨z,hz,?_⟩
      intro u hu y hy
      rcases List.mem_cons.mp hu with rfl | mem
      · exact Nat.lt_of_lt_of_le lt (least y hy)
      · exact Nat.lt_trans lt (prior u mem y hy)
  · rcases branch_sound eq fork with hl | hr
    · exact .inl (hl.transport sat)
    · obtain ⟨z,hz⟩ := hr.transport sat
      exact .inr ⟨z,hz,fresh _⟩

/-- A successful refutation returns unused work. A fork may discard the
path only if *both* alternatives are refuted, sharing one node budget.
Large systems can still refute conflicting whole-word aliases. They skip
expansion. Exhausted budgets never count as a refutation. -/
private def refute (space : Nat) : Nat → Nat → List Test → Trail → Option Nat
  | 0, _, _, _ | _, 0, _, _ => none
  | depth+1, left+1, ts, seen =>
    let us := ts.map normalize
    if us ∈ seen then some left else if us.all possible then
      match choose us with
      | none => none
      | some t =>
        if small space us then
          match assignment t.1 t.2.1 with
          | some f => refute space depth left (us.map (rewriteTest f)) []
          | none =>
            if aliases us.length us then
              match branch t.1 t.2.1 with
              | none => none
              | some (l,r) =>
                (refute space depth left (us.map (rewriteTest l)) []).bind fun rest =>
                  refute space depth rest (us.map (rewriteTest r)) (if track t then us :: seen else [])
            else some left
        else if aliases us.length us then none else some left
    else some left

private theorem refute_sound (space : Nat) {w : World} {ts : List Test}
    (h : Satisfies w ts) {seen : Trail} (prior : Earlier seen w) (depth fuel : Nat) :
    refute space depth fuel ts seen = none := by
  induction depth generalizing w ts fuel seen with
  | zero => rfl
  | succ d ih =>
    cases fuel with
    | zero => rfl
    | succ n =>
      have current : Satisfies w (ts.map normalize) := by
        intro u hu
        obtain ⟨t,ht,rfl⟩ := List.mem_map.mp hu
        exact normalize_sound (h t ht)
      have unseen : ts.map normalize ∉ seen := fun mem =>
        Nat.lt_irrefl _ (prior _ mem w current)
      obtain ⟨v,sat,least⟩ := minimal current
      have old : Earlier seen v := fun u hu z hz =>
        Nat.lt_of_le_of_lt (least _ current) (prior u hu z hz)
      have ok := List.all_eq_true.mpr fun t ht => possible_sound (sat t ht)
      rw [refute, if_neg unseen, if_pos ok]
      split
      · rfl
      · rename_i t hit
        have eq := chosen_eq sat hit
        split
        · split
          · rename_i f step
            obtain ⟨z,hz⟩ := (assignment_sound eq step).transport sat
            exact ih hz (fresh _) _
          · rw [if_pos (aliases_sound sat _)]
            split
            · rfl
            · rename_i l r fork
              rcases alternatives sat least old eq fork with ⟨z,hz⟩ | ⟨z,hz,older⟩
              · rw [ih hz (fresh _)]
                rfl
              · cases refute space d n ((ts.map normalize).map (rewriteTest l)) []
                · rfl
                · exact ih hz older _
        · rw [if_pos (aliases_sound sat _)]

private def decode (f : String × String × Bool) : Test :=
  (unpack f.1, unpack f.2.1, f.2.2)

/-- This optional refutation pass grows with the problem and the
enumeration round. Its failure has no bearing on satisfiability. -/
private def reject (ts : List Test) (round : Nat) : Bool :=
  let work := (Recompress.testBound ts + 1) * (round + 1)
  (refute (4*work) work (4*work) ts []).isSome

private theorem reject_sound {ts : List Test} (h : Recompress.Sat ts) (n : Nat) :
    reject ts n = false := by
  obtain ⟨w,hw⟩ := h
  simp only [reject,refute_sound _ hw (fresh _), Option.isSome_none]

/-- Complete decision of the path condition, with no user-supplied
fuel, input-length assumption or inconclusive result. -/
def feasible (fs : Facts) : Bool :=
  let ts := fs.map decode
  Recompress.decideWords (reject ts) ts

private theorem decode_correct (w : World) (fs : Facts) :
    Satisfies w (fs.map decode) ↔ Holds w fs := by
  simp only [Satisfies, Holds, List.forall_mem_map]
  refine forall_congr' fun x => forall_congr' fun _ => ?_
  rw [Bool.eq_iff_iff (a := (_ == _))]
  simp only [Consistent,decode,value,beq_iff_eq,String.ofList_inj]

theorem feasible_iff (fs : Facts) : feasible fs = true ↔ ∃ w, Holds w fs := by
  rw [feasible, Recompress.decideWords_iff _ _ reject_sound]
  exact exists_congr fun w => decode_correct w fs

theorem feasible_of_holds {w : World} {fs : Facts} (h : Holds w fs) : feasible fs = true :=
  (feasible_iff fs).mpr ⟨w,h⟩

theorem infeasible_iff (fs : Facts) : feasible fs = false ↔ ∀ w, ¬Holds w fs := by
  rw [← Bool.not_eq_true, feasible_iff, not_exists]

#print axioms value_literal
#print axioms value_join
#print axioms value_variableText
#print axioms feasible_of_holds
#print axioms feasible_iff
#print axioms infeasible_iff
end Risp.HandlerGroup.Strings
