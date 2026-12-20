import HandlerSCTShannon

/-!
Read a packed forest directly in its chosen order. A dense level names
the original slot and arc through the order list. The layout then maps
the slot back to the logical argument used by a size-change graph.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact

structure Packed where
  layout : Layout
  order : List Var
  table : Table

namespace Packed

def Member (s : Packed) (g : Graph) : Prop :=
  eval (s.table.root (key g)) (pull 0 s.order
    (s.layout.pull fun x => decide (g.arcs[x.1]? = some x.2))) = true

instance (s : Packed) (g : Graph) : Decidable (s.Member g) := by
  unfold Member
  infer_instance

/-- Interpret the tests at each dense level in the original variable
space. An absent level has value false, so only its low edge is enabled. -/
private def decode (xs : List Var) (r : Replacement) : Replacement where
  test x b := match xs[x.1]? with
    | some y => r.test y b
    | none => .leaf (false == b)
  value f := pull 0 xs (r.value f)
  reduced x b := by
    split
    · exact r.reduced _ _
    · trivial
  truth x b f := by
    simp only [pull,Nat.sub_zero]
    cases xs[x.1]? with
    | none => rfl
    | some y => exact r.truth y b f

private def check (r : Replacement) (d : BDD) : Bool :=
  decide ((substitute r d empty).1 = .leaf false)

private theorem check_iff (r : Replacement) (d : BDD) :
    check r d = true ↔ ∀ f, eval d (r.value f) = false := by
  obtain ⟨_,red,truth⟩ := substitute_spec r d empty_good
  rw [check,decide_eq_true_eq]
  constructor
  · intro eq f
    rw [← truth,eq,eval]
  · intro h
    apply canonical red (show Reduced (.leaf false) from trivial)
    intro f
    rw [truth,h,eval]

def safe (s : Packed) : Bool :=
  s.table.data.keys.all fun k =>
    if k.src = k.dst then
      check (decode s.order (rootsAt s.layout k.width)) (s.table.root k)
    else true

/-- Missing buckets denote false. A semantics-preserving repack may
drop such keys, so compare the two checks over all possible keys. -/
private theorem all_iff (t : Table) (r : Nat → Replacement) :
    (t.data.keys.all fun k =>
      if k.src = k.dst then check (r k.width) (t.root k) else true) = true ↔
      ∀ k : Key, k.src = k.dst → ∀ f, eval (t.root k) ((r k.width).value f) = false := by
  rw [List.all_eq_true]
  constructor
  · intro h k loop
    by_cases present : k ∈ t.data.keys
    · have test := h k present
      rwa [if_pos loop,check_iff] at test
    · have miss : t.root k = .leaf false :=
        Std.HashMap.getD_eq_fallback fun hit => present (Std.HashMap.mem_keys.mpr hit)
      intro f
      rw [miss,eval]
  · intro h k _
    split
    · exact (check_iff _ _).mpr (h k (by assumption))
    · rfl

variable {s : Packed} {t : Table}

theorem member_iff
    (eq : ∀ k f, eval (s.table.root k) (pull 0 s.order f) = eval (t.root k) f)
    (g : Graph) : s.Member g ↔ MemberAt s.layout t g := by
  rw [Member,eq,MemberAt]

theorem safe_eq
    (eq : ∀ k f, eval (s.table.root k) (pull 0 s.order f) = eval (t.root k) f) :
    s.safe = allSafe s.layout t := by
  rw [Bool.eq_iff_iff,safe,all_iff s.table (fun n => decode s.order (rootsAt s.layout n))]
  refine Iff.trans ?_ (all_iff t (rootsAt s.layout)).symm
  simp only [decode,eq]

theorem safe_iff (ok : ValidAt s.layout t)
    (eq : ∀ k f, eval (s.table.root k) (pull 0 s.order f) = eval (t.root k) f) :
    s.safe = true ↔ ∀ g, s.Member g → passes g = true := by
  simp only [safe_eq eq,allSafe_iff ok,member_iff eq]

#print axioms safe_iff
end Packed
end Risp.HandlerGroup.SizeChange.ROBDD.Exact
