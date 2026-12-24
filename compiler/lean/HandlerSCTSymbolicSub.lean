import HandlerSCTCoverage
import HandlerSCTSubsumption

/-!
To test coverage up to subsumption, restrict each stored cube's
upward closure to the query. Each slot then ranges over alternatives
already present in the query. No concrete graph list is generated.
-/
namespace Risp.HandlerGroup.SizeChange.Symbolic

def Dominated (cs : List Cube) (g : Graph) : Prop := ∃ h, Member cs h ∧ Sub h g

/-- An empty intersection or a width mismatch discards this branch. -/
private def restrictSlots : Domains → Domains → Option Domains
  | [], [] => some []
  | x :: xs, y :: ys =>
    let keep := x.filter fun a => y.any fun b => subArc b a
    if keep.isEmpty then none else (restrictSlots xs ys).map (keep :: ·)
  | _, _ => none

private theorem restrictSlots_iff {xs : Domains} {as : List Arc}
    (query : Represents xs as) (ys : Domains) :
    (∃ zs, restrictSlots xs ys = some zs ∧ Represents zs as) ↔
      ∃ bs, Represents ys bs ∧ bs.isEqv as subArc = true := by
  induction xs generalizing as ys with
  | nil =>
    cases as with
    | cons => contradiction
    | nil =>
      cases ys with
      | nil => exact ⟨fun _ => ⟨[],trivial,rfl⟩, fun _ => ⟨[],rfl,trivial⟩⟩
      | cons =>
        constructor
        · rintro ⟨_,hit,_⟩; contradiction
        · rintro ⟨_ | _,h,r⟩ <;> contradiction
  | cons x xs ih =>
    cases as with
    | nil => contradiction
    | cons a as =>
      cases ys with
      | nil =>
        constructor
        · rintro ⟨_,hit,_⟩; contradiction
        · rintro ⟨_ | _,h,r⟩ <;> contradiction
      | cons y ys =>
        let keep := x.filter fun t => y.any fun b => subArc b t
        change (∃ zs, (if keep.isEmpty then none else
          (restrictSlots xs ys).map (keep :: ·)) = some zs ∧ Represents zs (a :: as)) ↔ _
        constructor
        · rintro ⟨zs,hit,rep⟩
          split at hit
          · contradiction
          obtain ⟨rest,found,rfl⟩ := Option.map_eq_some_iff.mp hit
          obtain ⟨b,hb,sub⟩ := List.any_eq_true.mp (List.mem_filter.mp rep.1).2
          obtain ⟨bs,p,q⟩ := (ih query.2 ys).mp ⟨rest,found,rep.2⟩
          exact ⟨b::bs,⟨hb,p⟩,Bool.and_eq_true_iff.mpr ⟨sub,q⟩⟩
        · rintro ⟨_ | ⟨b,bs⟩,rep,sub⟩
          · contradiction
          obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp sub
          have mem : a ∈ keep :=
            List.mem_filter.mpr ⟨query.1,List.any_eq_true.mpr ⟨b,rep.1,head⟩⟩
          have nonempty : ¬ keep.isEmpty := fun h => by simp [List.isEmpty_iff.mp h] at mem
          obtain ⟨rest,found,p⟩ := (ih query.2 ys).mpr ⟨bs,rep.2,tail⟩
          exact ⟨keep::rest,by rw [if_neg nonempty,found]; rfl,⟨mem,p⟩⟩

private def restrictCube (c d : Cube) : Option Cube :=
  if d.src = c.src ∧ d.dst = c.dst then
    (restrictSlots c.slots d.slots).map fun slots => { c with slots }
  else none

private theorem restrictCube_iff {c : Cube} {g : Graph} (hc : Holds c g) (cs : List Cube) :
    Member (cs.filterMap (restrictCube c)) g ↔ Dominated cs g := by
  constructor
  · rintro ⟨u,hu,ok⟩
    obtain ⟨d,hd,hit⟩ := List.mem_filterMap.mp hu
    unfold restrictCube at hit
    split at hit
    · rename_i ends
      obtain ⟨slots,found,rfl⟩ := Option.map_eq_some_iff.mp hit
      obtain ⟨bs,rep,sub⟩ := (restrictSlots_iff hc.2.2 d.slots).mp ⟨slots,found,ok.2.2⟩
      exact ⟨⟨d.src,d.dst,bs⟩,⟨d,hd,rfl,rfl,rep⟩,
        ends.1.trans hc.1,ends.2.trans hc.2.1,sub⟩
    · contradiction
  · rintro ⟨h,⟨d,hd,rep⟩,sub⟩
    have ends : d.src = c.src ∧ d.dst = c.dst :=
      ⟨rep.1.trans (sub.src.trans hc.1.symm),rep.2.1.trans (sub.dst.trans hc.2.1.symm)⟩
    obtain ⟨slots,found,held⟩ := (restrictSlots_iff hc.2.2 d.slots).mpr
      ⟨h.arcs,rep.2.2,sub.2.2⟩
    refine ⟨{ c with slots },List.mem_filterMap.mpr ⟨d,hd,?_⟩,hc.1,hc.2.1,held⟩
    rw [restrictCube,if_pos ends,found]
    rfl

/-- Repeated paths often fit in one stored cube without any widening.
Only build the restricted union when that short test fails. -/
def covered (c : Cube) (cs : List Cube) : Bool :=
  cs.any (fun d => includes d c) || contained c (cs.filterMap (restrictCube c))

theorem covered_iff (c : Cube) (cs : List Cube) :
    covered c cs = true ↔ ∀ g, Holds c g → Dominated cs g := by
  rw [covered, Bool.or_eq_true, List.any_eq_true, contained_iff]
  constructor
  · rintro (⟨d,hd,inc⟩ | full) g hg
    · exact ⟨g,⟨d,hd,includes_sound inc hg⟩,Sub.refl g⟩
    · exact (restrictCube_iff hg cs).mp (full g hg)
  · exact fun full => .inr fun g hg => (restrictCube_iff hg cs).mpr (full g hg)

#print axioms covered_iff
end Risp.HandlerGroup.SizeChange.Symbolic
