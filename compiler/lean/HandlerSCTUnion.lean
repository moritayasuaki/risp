import HandlerSCTDiagram

/-!
Exact union of factored paths. Two cubes with common endpoints can
share all but one slot and take the union at that slot. Combining two
independent differences this way could lose a correlation.
-/
namespace Risp.HandlerGroup.SizeChange.Symbolic

def wider (x y : List Arc) : Bool :=
  y.all (fun a => decide (a ∈ x))

theorem wider_subset {x y : List Arc} (h : wider x y = true) : y ⊆ x :=
  fun _ ha => of_decide_eq_true (List.all_eq_true.mp h _ ha)

def contains : Domains → Domains → Bool
  | [], [] => true
  | x :: xs, y :: ys => wider x y && contains xs ys
  | _, _ => false

theorem widen {xs ys : Domains} {as : List Arc}
    (h : contains xs ys = true) (p : Represents ys as) : Represents xs as := by
  induction xs generalizing ys as with
  | nil =>
    cases ys with
    | nil => exact p
    | cons => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      cases as with
      | nil => contradiction
      | cons a as =>
        obtain ⟨xy,rest⟩ := Bool.and_eq_true_iff.mp h
        exact ⟨wider_subset xy p.1,ih rest p.2⟩

/-- Every assignment of d is allowed in c, with the same endpoints. -/
def includes (c d : Cube) : Bool :=
  decide (c.src = d.src ∧ c.dst = d.dst) && contains c.slots d.slots

theorem includes_sound {c d : Cube} (h : includes c d = true) {g : Graph}
    (hd : Holds d g) : Holds c g := by
  simp only [includes, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.trans hd.1, h.1.2.trans hd.2.1, widen h.2 hd.2.2⟩

/-- A difference at the head is safe only if the tails denote the
same set of assignments. The order of alternatives need not agree. -/
private def unionSlots : Domains → Domains → Option Domains
  | [], [] => some []
  | x :: xs, y :: ys =>
    if wider x y && wider y x then
      (unionSlots xs ys).map (x :: ·)
    else if contains xs ys && contains ys xs then
      some ((x ++ y).eraseDups :: xs)
    else none
  | _, _ => none

private theorem unionSlots_iff {xs ys zs : Domains} (ok : unionSlots xs ys = some zs)
    (as : List Arc) : Represents zs as ↔ Represents xs as ∨ Represents ys as := by
  induction xs generalizing ys zs as with
  | nil =>
    cases ys with
    | nil => cases ok; simp
    | cons => contradiction
  | cons x xs ih =>
    cases ys with
    | nil => contradiction
    | cons y ys =>
      rw [unionSlots] at ok
      split at ok
      · rename_i same
        obtain ⟨tail,found,rfl⟩ := Option.map_eq_some_iff.mp ok
        obtain ⟨xy,yx⟩ := Bool.and_eq_true_iff.mp same
        cases as with
        | nil => simp [Represents]
        | cons a as =>
          have eq : a ∈ x ↔ a ∈ y := ⟨fun ha => wider_subset yx ha,fun ha => wider_subset xy ha⟩
          simp only [Represents,ih found,eq,and_or_left]
      · split at ok
        · rename_i same
          cases ok
          obtain ⟨xy,yx⟩ := Bool.and_eq_true_iff.mp same
          have eq {as} : Represents xs as ↔ Represents ys as := ⟨widen yx,widen xy⟩
          cases as <;> simp only [Represents,List.mem_eraseDups,List.mem_append,eq,or_and_right,
            or_self]
        · contradiction

private def combine (c d : Cube) : Option Cube :=
  if includes d c then some d
  else if includes c d then some c
  else if c.src = d.src ∧ c.dst = d.dst then
    (unionSlots c.slots d.slots).map fun slots => ⟨c.src,c.dst,slots⟩
  else none

private theorem combine_iff {c d u : Cube} (ok : combine c d = some u) (g : Graph) :
    Holds u g ↔ Holds c g ∨ Holds d g := by
  unfold combine at ok
  split at ok
  · rename_i covers
    cases ok
    exact ⟨Or.inr, fun h => h.elim (includes_sound covers) id⟩
  split at ok
  · rename_i covers
    cases ok
    exact ⟨Or.inl, fun h => h.elim id (includes_sound covers)⟩
  split at ok
  · rename_i ends
    obtain ⟨slots,hit,rfl⟩ := Option.map_eq_some_iff.mp ok
    simp only [Holds,ends.1,ends.2,unionSlots_iff hit,and_or_left]
  · contradiction

/-- Restart after each merge since a larger cube may now include
a previously incomparable cube. Every restart removes one element,
so the input length suffices for all possible merges. -/
private def offer : Nat → List Cube → Cube → List Cube
  | 0, cs, c => c :: cs
  | n+1, cs, c =>
    match cs.findSome? (fun d => (combine c d).map (d, ·)) with
    | none => c :: cs
    | some (d,u) => if u = d then cs else offer n (cs.erase d) u

private theorem member_cons {c : Cube} {cs : List Cube} {g : Graph} :
    Member (c :: cs) g ↔ Holds c g ∨ Member cs g := by
  simp [Member]

private theorem offer_iff (n : Nat) (cs : List Cube) (c : Cube) (g : Graph) :
    Member (offer n cs c) g ↔ Holds c g ∨ Member cs g := by
  induction n generalizing cs c with
  | zero => exact member_cons
  | succ n ih =>
    rw [offer]
    split
    · exact member_cons
    · rename_i d u found
      obtain ⟨x,hx,hit⟩ := List.exists_of_findSome?_eq_some found
      obtain ⟨y,union,pair⟩ := Option.map_eq_some_iff.mp hit
      cases pair
      have eq := combine_iff union g
      split
      · rename_i same
        subst u
        refine ⟨Or.inr, fun h => h.elim (fun hc => ?_) id⟩
        exact ⟨d,hx,eq.mpr (.inl hc)⟩
      · have decomp : Member cs g ↔ Member (d :: cs.erase d) g := by
          simp only [Member,(List.perm_cons_erase hx).mem_iff]
        rw [ih,eq,decomp,member_cons,or_assoc]

/-- Only incoming products need to be compared with the stored cover. -/
def insertAll (seen extra : List Cube) :=
  extra.foldl (offer (seen.length + extra.length)) seen

theorem insertAll_iff {seen extra : List Cube} {g : Graph} :
    Member (insertAll seen extra) g ↔ Member (seen ++ extra) g := by
  have aux (n : Nat) (xs seen : List Cube) :
      Member (xs.foldl (offer n) seen) g ↔ Member seen g ∨ Member xs g := by
    induction xs generalizing seen with
    | nil => simp [Member]
    | cons c cs ih =>
      rw [List.foldl_cons,ih,offer_iff,member_cons]
      exact or_assoc.trans or_left_comm
  rw [insertAll,aux]
  simp only [Member,List.mem_append,or_and_right,exists_or]

def pack (cs : List Cube) := insertAll [] cs

theorem pack_iff {cs : List Cube} {g : Graph} : Member (pack cs) g ↔ Member cs g := by
  rw [pack,insertAll_iff,List.nil_append]

#print axioms includes_sound
#print axioms pack_iff
end Risp.HandlerGroup.SizeChange.Symbolic
