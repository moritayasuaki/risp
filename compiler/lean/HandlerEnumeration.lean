import HandlerCompressionSize

/-!
Exhaustive witness search over the finite support of a positive system.
Erasing every letter absent from the equations is a homomorphism fixing
the literals. Applying it to all variables preserves every equality and
can only shorten their values. Unused variables can be empty.
-/
namespace Risp.HandlerGroup.Recompress
namespace Enumeration

private def letters (s : System) :=
  ((sides s).flatten.filterMap fun
    | .lit a => some a
    | .var _ => none).eraseDups

private def keys (s : System) :=
  ((sides s).flatten.filterMap fun
    | .var i => some i
    | .lit _ => none).eraseDups

private def InAlphabet (alphabet xs : List Nat) := ∀ a ∈ xs, a ∈ alphabet

private def Allowed (p : List Nat → Bool) (xs : List Nat) := ∀ ys, ys <+: xs → p ys = true

private theorem allowed_cons (p : List Nat → Bool) (a : Nat) (xs : List Nat) :
    Allowed p (a :: xs) ↔ p [] = true ∧ Allowed (fun ys => p (a::ys)) xs := by
  constructor
  · intro ok
    exact ⟨ok _ List.nil_prefix, fun ys h => ok _ (List.cons_prefix_cons.mpr ⟨rfl,h⟩)⟩
  · rintro ⟨empty,more⟩ ys h
    rcases List.prefix_cons_iff.mp h with rfl | ⟨zs,rfl,pref⟩
    · exact empty
    · exact more zs pref

/-- Test every partial prefix and stop generating this word at the first
conflict. No layer of the word enumeration has to be materialized. -/
private def exactWord (alphabet : List Nat) :
    Nat → (List Nat → Bool) → (List Nat → Bool) → Bool
  | 0, p, k => p [] && k []
  | n+1, p, k => p [] && alphabet.any fun a =>
      exactWord alphabet n (fun xs => p (a::xs)) (fun xs => k (a::xs))

private theorem exactWord_iff (alphabet : List Nat) (n : Nat) (p k : List Nat → Bool) :
    exactWord alphabet n p k = true ↔
      ∃ xs, xs.length = n ∧ InAlphabet alphabet xs ∧ Allowed p xs ∧ k xs = true := by
  induction n generalizing p k with
  | zero => simp [exactWord,InAlphabet,Allowed]
  | succ n ih =>
    simp only [exactWord,Bool.and_eq_true,List.any_eq_true,ih]
    constructor
    · rintro ⟨empty,a,ha,xs,hx,inside,ok,hit⟩
      refine ⟨a::xs,by simp [hx],?_,(allowed_cons ..).mpr ⟨empty,ok⟩,hit⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | mem
      · exact ha
      · exact inside b mem
    · rintro ⟨_|⟨a,xs⟩,len,inside,ok,hit⟩
      · contradiction
      · obtain ⟨empty,more⟩ := (allowed_cons ..).mp ok
        exact ⟨empty,a,inside a (by simp),xs,Nat.succ.inj len,
          fun b hb => inside b (List.mem_cons_of_mem _ hb),more,hit⟩

private def anyWord (alphabet : List Nat) (p k : List Nat → Bool) :
    Nat → Nat → Bool
  | start, 0 => exactWord alphabet start p k
  | start, n+1 => exactWord alphabet start p k || anyWord alphabet p k (start+1) n

private theorem anyWord_iff (alphabet : List Nat) (p k : List Nat → Bool) (start n : Nat) :
    anyWord alphabet p k start n = true ↔ ∃ xs, start ≤ xs.length ∧ xs.length ≤ start + n ∧
      InAlphabet alphabet xs ∧ Allowed p xs ∧ k xs = true := by
  induction n generalizing start with
  | zero =>
    rw [anyWord,exactWord_iff]
    constructor
    · rintro ⟨xs,len,inside,hit⟩
      exact ⟨xs,by omega,by omega,inside,hit⟩
    · rintro ⟨xs,lo,hi,inside,hit⟩
      exact ⟨xs,by omega,inside,hit⟩
  | succ n ih =>
    rw [anyWord,Bool.or_eq_true_iff,exactWord_iff,ih]
    constructor
    · rintro (⟨xs,len,inside,hit⟩ | ⟨xs,lo,hi,inside,hit⟩) <;>
        exact ⟨xs,by omega,by omega,inside,hit⟩
    · rintro ⟨xs,lo,hi,inside,hit⟩
      by_cases same : xs.length = start
      · exact .inl ⟨xs,same,inside,hit⟩
      · exact .inr ⟨xs,by omega,by omega,inside,hit⟩

/-- The forced prefix ends at the first unknown variable. Include the
current partial word when that is the first unknown. An end marker makes
a complete side incompatible with any strict extension. -/
private def front (g : Valuation) (rest : List Nat) (i : Nat) (xs : List Nat) :
    Seq → List (Option Nat)
  | [] => [none]
  | .lit a :: u => some a :: front g rest i xs u
  | .var j :: u =>
    if j = i then xs.map some
    else if j ∈ rest then []
    else (g j).map some ++ front g rest i xs u

private def plausible (s : System) (g : Valuation) (rest : List Nat) (i : Nat) (xs : List Nat) :=
  s.all fun e =>
    let a := front g rest i xs e.1
    let b := front g rest i xs e.2
    a.isPrefixOf b || b.isPrefixOf a

private def erase (s : System) (xs : List Nat) := xs.filter fun a => decide (a ∈ letters s)

private theorem front_prefix {s : System} {f g : Valuation} {rest : List Nat} {i xs}
    (same : ∀ j ∈ keys s, j ∉ i::rest → g j = erase s (f j))
    (part : xs <+: erase s (f i)) {u : Seq} (inside : ∀ a ∈ u, a ∈ (sides s).flatten) :
    front g rest i xs u <+: (erase s (eval f u)).map some ++ [none] := by
  induction u with
  | nil => exact List.prefix_rfl
  | cons a u ih =>
    have first := inside a (by simp)
    have tail := ih fun b hb => inside b (List.mem_cons_of_mem _ hb)
    unfold eval erase at *
    cases a with
    | lit c =>
      have mem : c ∈ letters s :=
        List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨_,first,rfl⟩)
      simpa [front,expand,mem] using tail
    | var j =>
      have mem : j ∈ keys s :=
        List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨_,first,rfl⟩)
      simp only [front,List.flatMap_cons,expand,List.filter_append,List.map_append,
        List.append_assoc]
      split
      · subst j
        exact (part.map some).trans (List.prefix_append ..)
      · split
        · exact List.nil_prefix
        · rw [same j mem (by simp_all)]
          obtain ⟨ys,h⟩ := tail
          exact ⟨ys, by rw [List.append_assoc,h]⟩

private theorem allowed_value {s : System} {f g : Valuation} {rest : List Nat} {i}
    (model : Models f s) (same : ∀ j ∈ keys s, j ∉ i::rest → g j = erase s (f j)) :
    Allowed (plausible s g rest i) (erase s (f i)) := by
  intro xs part
  apply List.all_eq_true.mpr
  intro e he
  have left : e.1 ∈ sides s := List.mem_flatMap.mpr ⟨e,he,by simp⟩
  have right : e.2 ∈ sides s := List.mem_flatMap.mpr ⟨e,he,by simp⟩
  have l := front_prefix same part (u := e.1) (fun a ha => List.mem_flatten.mpr ⟨_,left,ha⟩)
  have r := front_prefix same part (u := e.2) (fun a ha => List.mem_flatten.mpr ⟨_,right,ha⟩)
  rw [model e he] at l
  simpa only [Bool.or_eq_true,List.isPrefixOf_iff_prefix] using List.prefix_or_prefix_of_prefix l r

private def set (g : Valuation) (i : Nat) (xs : List Nat) : Valuation :=
  fun j => if j = i then xs else g j

private def seek (s : System) (n : Nat) (alphabet : List Nat) :
    List Nat → Valuation → Bool
  | [], g => s.all fun e => eval g e.1 == eval g e.2
  | i :: rest, g => anyWord alphabet (plausible s g rest i)
      (fun xs => seek s n alphabet rest (set g i xs)) 0 n

private theorem seek_sound {s n alphabet rest g}
    (hit : seek s n alphabet rest g = true) (short : Short g n) : Has s n := by
  induction rest generalizing g with
  | nil =>
    exact ⟨g,fun e he => eq_of_beq (List.all_eq_true.mp hit e he),short⟩
  | cons i rest ih =>
    rw [seek,anyWord_iff] at hit
    obtain ⟨xs,_,hi,_,_,ok⟩ := hit
    apply ih ok
    intro j
    unfold set
    split
    · omega
    · exact short j

private theorem erased {s : System} {f g : Valuation}
    (same : ∀ i ∈ keys s, g i = erase s (f i))
    {u : Seq} (inside : ∀ a ∈ u, a ∈ (sides s).flatten) :
    eval g u = erase s (eval f u) := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    have first := inside a (by simp)
    have tail := ih fun b hb => inside b (List.mem_cons_of_mem _ hb)
    unfold eval erase at *
    cases a with
    | lit c =>
      have mem : c ∈ letters s :=
        List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨_,first,rfl⟩)
      simp [expand,mem,tail]
    | var i =>
      have mem : i ∈ keys s :=
        List.mem_eraseDups.mpr (List.mem_filterMap.mpr ⟨_,first,rfl⟩)
      simp [expand,same i mem,tail]

private theorem seek_complete {s : System} {f : Valuation} {n : Nat}
    (model : Models f s) (short : Short f n) {rest : List Nat} {g : Valuation}
    (same : ∀ i ∈ keys s, i ∉ rest → g i = erase s (f i)) :
    seek s n (letters s) rest g = true := by
  induction rest generalizing g with
  | nil =>
    have assigned := fun i hi => same i hi (by simp)
    rw [seek]
    apply List.all_eq_true.mpr
    intro e he
    have left : e.1 ∈ sides s := List.mem_flatMap.mpr ⟨e,he,by simp⟩
    have right : e.2 ∈ sides s := List.mem_flatMap.mpr ⟨e,he,by simp⟩
    apply beq_iff_eq.mpr
    rw [erased assigned (u := e.1) (fun a ha => List.mem_flatten.mpr ⟨_,left,ha⟩),
        erased assigned (u := e.2) (fun a ha => List.mem_flatten.mpr ⟨_,right,ha⟩),model e he]
  | cons i rest ih =>
    rw [seek,anyWord_iff,Nat.zero_add]
    refine ⟨erase s (f i), Nat.zero_le _, Nat.le_trans (List.length_filter_le _ _) (short i), ?_, allowed_value model same, ?_⟩
    · intro a ha
      exact of_decide_eq_true (List.mem_filter.mp ha).2
    · apply ih
      intro j hj unused
      unfold set
      split
      · subst j; rfl
      · exact same j hj (by simp_all)

end Enumeration
open Enumeration

def boundedSat (s : System) (n : Nat) : Bool :=
  seek s n (letters s) (keys s) (fun _ => [])

theorem boundedSat_iff (s : System) (n : Nat) :
    boundedSat s n = true ↔ Has s n := by
  constructor
  · exact fun h => seek_sound h (fun _ => Nat.zero_le _)
  · rintro ⟨f,model,short⟩
    exact seek_complete model short (fun _ mem nm => False.elim (nm mem))

#print axioms boundedSat_iff
end Risp.HandlerGroup.Recompress
