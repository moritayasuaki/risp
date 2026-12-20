import HandlerSections
import HandlerPairCompress
import HandlerSectionSize

/-!
A global coloring compresses a quarter of the explicit unequal pairs.
To respect variable boundaries we expose at most one letter at each end.
A live middle never participates in a pair that crosses its boundary.
-/
namespace Risp.HandlerGroup.Recompress
namespace PairStep

private structure Split (c : Nat → Bool) (w : List Nat) where
  lo : List Nat
  mid : List Nat
  hi : List Nat
  parts : w = lo ++ (mid ++ hi)
  size : lo.length + hi.length ≤ 2
  left : mid ≠ [] → ∀ x,
    ¬ ((x ++ lo).getLast?.map c = some true ∧ mid.head?.map c = some false)
  right : mid ≠ [] → ∀ y,
    ¬ (mid.getLast?.map c = some true ∧ (hi ++ y).head?.map c = some false)

private theorem first (c : Nat → Bool) (w : List Nat) :
    ∃ lo rest, w = lo ++ rest ∧ lo.length ≤ 1 ∧
      ∀ x, ¬ ((x ++ lo).getLast?.map c = some true ∧ rest.head?.map c = some false) := by
  cases w with
  | nil => exact ⟨[],[],rfl,by simp,by simp⟩
  | cons a xs =>
    cases ha : c a
    · exact ⟨[a],xs,rfl,by simp,by simp [ha]⟩
    · exact ⟨[],a::xs,rfl,by simp,by simp [ha]⟩

private theorem last (c : Nat → Bool) (w : List Nat) :
    ∃ mid hi, w = mid ++ hi ∧ hi.length ≤ 1 ∧
      ∀ y, ¬ (mid.getLast?.map c = some true ∧ (hi ++ y).head?.map c = some false) := by
  rcases List.eq_nil_or_concat w with rfl|⟨xs,a,rfl⟩
  · exact ⟨[],[],rfl,by simp,by simp⟩
  · rw [List.concat_eq_append]
    cases ha : c a
    · exact ⟨xs ++ [a],[],by simp,by simp,by simp [ha]⟩
    · exact ⟨xs,[a],rfl,by simp,by simp [ha]⟩

private theorem split_exists (c : Nat → Bool) (w : List Nat) : Nonempty (Split c w) := by
  obtain ⟨lo,rest,rfl,ls,left⟩ := first c w
  obtain ⟨mid,hi,rfl,hs,right⟩ := last c rest
  refine ⟨⟨lo,mid,hi,rfl,by omega,?_,fun _ => right⟩⟩
  intro live x
  cases mid with
  | nil => contradiction
  | cons => exact left x

private def plan {c : Nat → Bool} {f : Valuation} (z : ∀ i, Split c (f i)) : Plan Nat where
  letter := id
  lo i := (z i).lo
  hi i := (z i).hi
  live i := decide ((z i).mid ≠ [])
  size i := (z i).size

private theorem forward {c : Nat → Bool} {f : Valuation} (z : ∀ i, Split c (f i)) :
    (plan z).Forward (fun a => [a]) (compress c) f (fun i => compress c (z i).mid) := by
  constructor
  · intro a; rfl
  · intro i dead
    have h : (z i).mid = [] := by simpa [plan] using dead
    simpa [plan,h] using (z i).parts
  · intro i live x y
    have h : (z i).mid ≠ [] := by simpa [plan] using live
    have noCross : ¬ ((x ++ (z i).lo).getLast?.map c = some true ∧
        ((z i).mid ++ ((z i).hi ++ y)).head?.map c = some false) := by
      have left := (z i).left h x
      cases eq : (z i).mid with
      | nil => contradiction
      | cons => rw [eq] at left; exact left
    simp only [plan,List.flatMap_singleton']
    have reassoc : x ++ (f i ++ y) =
        (x ++ (z i).lo) ++ ((z i).mid ++ ((z i).hi ++ y)) := by
      conv => lhs; rw [(z i).parts]
      simp only [List.append_assoc]
    rw [reassoc, compress_append _ _ _ noCross, compress_append _ _ _ ((z i).right h y)]


private theorem literal_adj (xs : List Nat) : adj (xs.map .lit) = edges xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b ys =>
      rw [List.map_cons, List.map_cons, adj, edges, ← List.map_cons, ih]

private theorem var_adj (buf : List Nat) (i : Nat) (u : Seq) :
    adj (buf.map .lit ++ .var i :: u) = edges buf ++ adj u := by
  induction buf with
  | nil => rfl
  | cons a xs ih =>
    cases xs with
    | nil => rfl
    | cons b ys =>
      simp only [List.map_cons, List.cons_append] at *
      rw [adj, ih, edges, List.cons_append]

private def cut (c : Nat → Bool) (p : Nat × Nat) := c p.1 && !(c p.2)
private def kept (c : Nat → Bool) (es : List (Nat × Nat)) := (es.filter (cut c)).length

private theorem add_kept (c : Nat → Bool) (es es' : List (Nat × Nat)) :
    kept c (es ++ es') = kept c es + kept c es' := by
  simp [kept, List.filter_append]

private theorem prefix_kept (c : Nat → Bool) (w : List Nat) (u : Seq) :
    kept c (edges w) + kept c (adj u) ≤ kept c (adj (w.map .lit ++ u)) := by
  induction w with
  | nil => simp [kept,edges]
  | cons a xs ih =>
    cases xs with
    | nil =>
      cases u with
      | nil => exact Nat.le_refl _
      | cons b ys =>
        cases b with
        | var => simp [edges,kept,adj]
        | lit =>
          simp only [List.map_cons,List.map_nil,List.singleton_append,edges,
            kept,List.filter_nil,List.length_nil,Nat.zero_add,adj]
          rw [List.filter_cons]
          split <;> simp
    | cons b ys =>
      simp only [List.map_cons, List.cons_append] at *
      rw [adj, edges]
      unfold kept at ih ⊢
      simp only [List.filter_cons]
      split <;> (try simp only [List.length_cons]) <;> omega

private theorem word_size (c : Nat → Bool) (p : Plan Nat) (idLit : p.letter = id) (u : Seq)
    (buf : List Nat) :
    ((p.cut buf u).flatMap (Plan.emit (compress c))).length +
      kept c (adj (buf.map .lit ++ u)) ≤ buf.length + u.length + 2 * countVar u := by
  induction u generalizing buf with
  | nil =>
    simp only [Plan.cut,List.flatMap_singleton,Plan.emit,List.length_map,List.append_nil,
      literal_adj,countVar,List.length_nil,Nat.mul_zero,Nat.add_zero]
    exact Nat.le_of_eq (compress_length _ _)
  | cons a xs ih =>
    cases a with
    | lit a =>
      have h := ih (buf ++ [a])
      simpa only [Plan.cut,idLit,id,List.map_append,List.map_singleton,List.append_assoc,
        List.singleton_append,List.length_append,List.length_nil,List.length_cons,
        countVar,Nat.zero_add,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h
    | var i =>
      rw [Plan.cut, countVar, var_adj, add_kept, List.length_cons]
      have size := p.size i
      split
      · have sav := ih (p.hi i)
        have rhs := prefix_kept c (p.hi i) xs
        have lhs := prefix_kept c buf ((p.lo i).map .lit)
        rw [← List.map_append] at lhs
        simp only [literal_adj] at lhs
        have len : (compress c (buf ++ p.lo i)).length + kept c (edges (buf ++ p.lo i)) =
            (buf ++ p.lo i).length := compress_length _ _
        rw [List.length_append] at len
        simp only [List.flatMap_cons,Plan.emit,List.length_append,List.length_map,
          List.length_cons,List.length_nil]
        omega
      · have sav := ih (buf ++ p.lo i ++ p.hi i)
        have a := prefix_kept c buf (((p.lo i ++ p.hi i).map .lit) ++ xs)
        have b := prefix_kept c (p.lo i ++ p.hi i) xs
        simp only [List.map_append,List.append_assoc,List.length_append] at sav a b ⊢
        omega


private theorem mass_size (c : Nat → Bool) (p : Plan Nat) (idLit : p.letter = id) (s : System) :
    mass (change (p.transform (compress c)) s) + kept c ((sides s).flatMap adj) ≤
      mass s + 2 * variables s := by
  simp only [mass, variables, sides_change, List.map_map]
  generalize sides s = words
  induction words with
  | nil => simp [kept]
  | cons u words ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, add_kept,
      Function.comp_apply]
    have h := word_size c p idLit u []
    simp only [List.map_nil,List.nil_append,List.length_nil,Nat.zero_add] at h
    unfold Plan.transform at ih ⊢
    omega

end PairStep

open PairStep

theorem pair_step {s : System} {d : Nat} (clean : Clean s) (sat : Has s d) :
    ∃ t, t.length = s.length ∧ variables t ≤ variables s ∧
      4 * mass t ≤ 3 * mass s + 12 * variables s + 2 * s.length ∧
      Has t d ∧ ∀ b, Has t b → Has s (2 * (b+2)) := by
  obtain ⟨c,good⟩ := chooseColor ((sides s).flatMap adj)
  rw [List.filter_eq_self.mpr (fun a ha => bne_iff_ne.mpr (clean a ha))] at good
  change ((sides s).flatMap adj).length ≤ 4 * kept c _ at good
  obtain ⟨f, model, short⟩ := sat
  let z := fun i => Classical.choice (split_exists c (f i))
  let p := plan z
  let t := change (p.transform (compress c)) s
  refine ⟨t,List.length_map _,p.vars_le _ _,?_,?_,?_⟩
  · have all := adj_total s
    have size := mass_size c p rfl s
    unfold t
    omega
  · refine ⟨fun i => compress c (z i).mid,?_,?_⟩
    · simpa only [List.flatMap_singleton'] using (forward z).models model
    · intro i
      change (compress c (z i).mid).length ≤ d
      have compressed := compress_length c (z i).mid
      have len := short i
      have eq := congrArg List.length (z i).parts
      simp only [List.length_append] at eq
      omega
  · rintro b ⟨g,hg,sg⟩
    let v := fun a : Nat => [a]
    refine ⟨p.restore v unpackPair g,?_,?_⟩
    · exact p.backward (fun _ => rfl)
        (fun xs _ => by simpa only [v,List.flatMap_singleton'] using decompress_pairs c xs) hg
    · exact p.restore_size unpackPair (fun _ => by simp [v]) pair_size sg

#print axioms pair_step

end Risp.HandlerGroup.Recompress
