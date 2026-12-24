import HandlerSCTSelectLayer

/-! A selector is a code membership test with one change at the
marker. Only words whose marker is true get a data attachment on
a mismatch. The other polarity always rejects a mismatch. -/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector

structure Bank where
  core : List Var
  j : Var
  tags : List Var
  data : List Var
  words : List Env
  label : Env → Fn
  q : Nat

namespace Bank
def tail (s : Bank) := s.j :: s.tags
def sel (s : Bank) := s.core ++ s.tail
def tests (s : Bank) := s.sel ++ s.data
def past (s : Bank) (xs : List Var) := s.core.filter xs.contains
def left (s : Bank) (xs : List Var) := s.core.filter (fun v => !xs.contains v)
def index (s : Bank) (xs : List Var) := xs.filter s.sel.contains
def args (s : Bank) (xs : List Var) := xs.filter (fun v => !s.sel.contains v)

def labels (s : Bank) := (cube s.tags).map s.label

def matchesAt (vs : List Var) (a b : Env) := vs.all fun v => a v == b v

def guard (s : Bank) : Fn := fun a => s.words.any fun c => matchesAt s.sel a c

def output (s : Bank) : Fn := fun a => s.words.any fun c =>
  matchesAt s.sel a c || (matchesAt s.core a c && c s.j && !a s.j && s.label c a)

structure Good (s : Bank) : Prop where
  nd : s.tests.Nodup
  large : 1 ≤ s.q ∧ 2*s.q ≤ s.core.length
  localize : ∀ c, within (s.label c) s.data
  tag : ∀ a b, same s.tags a b → s.label a = s.label b
  zero : ∃ a, ∀ c, s.label c a = false
  essential : ∀ v ∈ s.data, ∃ t, uses (s.label t) v
  fill : ∀ xs : List Var, xs ⊆ s.core → xs.length ≤ s.q →
    ∀ a, ∃ c ∈ s.words, same (xs ++ s.tail) a c
  unique : ∀ xs : List Var, xs ⊆ s.core → xs.length ≤ s.q →
    ∀ c ∈ s.words, ∀ d ∈ s.words, (∀ v ∈ s.core, v ∉ xs → c v = d v) → c = d
  few : ∀ xs : List Var, xs ⊆ s.core → xs.Nodup → s.core.length ≤ 2*xs.length →
    ∀ a, (s.words.filter (matchesAt xs a)).length ≤ 8

variable {s : Bank} {a b c d : Env} {xs ys : List Var} {v : Var}

theorem match_iff : matchesAt xs a b = true ↔ same xs a b := by
  simp [matchesAt,List.all_eq_true,same]

theorem guard_iff : s.guard a = true ↔ ∃ c ∈ s.words, same s.sel a c := by
  simp only [guard,List.any_eq_true,match_iff]

theorem output_iff : s.output a = true ↔ ∃ c ∈ s.words, same s.sel a c ∨
    (same s.core a c ∧ c s.j = true ∧ a s.j = false ∧ s.label c a = true) := by
  simp [output,match_iff,and_assoc]

theorem in_sel : v ∈ s.sel ↔ v ∈ s.core ∨ v = s.j ∨ v ∈ s.tags := by simp [sel,tail]

theorem in_past : v ∈ s.past xs ↔ v ∈ s.core ∧ v ∈ xs := by simp [past]
theorem in_left : v ∈ s.left xs ↔ v ∈ s.core ∧ v ∉ xs := by simp [left]
theorem in_index : v ∈ s.index xs ↔ v ∈ xs ∧ v ∈ s.sel := by simp [index]
theorem in_args : v ∈ s.args xs ↔ v ∈ xs ∧ v ∉ s.sel := by simp [args]

theorem core_mem (m : v ∈ s.core) : v ∈ s.sel := in_sel.mpr (.inl m)
theorem marker (s : Bank) : s.j ∈ s.sel := in_sel.mpr (.inr (.inl rfl))
theorem tag_mem (m : v ∈ s.tags) : v ∈ s.sel := in_sel.mpr (.inr (.inr m))

theorem Good.disjoint (h : Good s) (m : v ∈ s.data) : v ∉ s.sel :=
  fun e => (List.nodup_append.mp h.nd).2.2 v e v m rfl
theorem Good.out (h : Good s) (m : v ∈ s.core) : v ∉ s.tail :=
  fun e => (List.nodup_append.mp (List.nodup_append.mp h.nd).1).2.2 v m v e rfl
theorem Good.cnd (h : Good s) : s.core.Nodup :=
  (List.nodup_append.mp (List.nodup_append.mp h.nd).1).1

theorem output_core (ok : s.output a = true) : ∃ c ∈ s.words, same s.core a c := by
  obtain ⟨c,m,w⟩ := output_iff.mp ok
  exact ⟨_,m,w.elim (fun e i mi => e _ (core_mem mi)) And.left⟩

theorem Good.recognize (h : Good s) (mc : c ∈ s.words) (md : d ∈ s.words)
    (e : same s.core c d) : c = d :=
  h.unique [] (by simp) (Nat.zero_le _) _ mc _ md fun v m _ => e v m

theorem output_yes (mc : c ∈ s.words) (e : same s.sel a c) : s.output a = true :=
  output_iff.mpr ⟨_,mc,.inl e⟩

theorem Good.at_word (h : Good s) (mc : c ∈ s.words) (e : same s.core a c) :
    s.output a = true ↔ same s.tail a c ∨
      (c s.j = true ∧ a s.j = false ∧ s.label c a = true) := by
  rw [output_iff]
  constructor
  · rintro ⟨d,md,w⟩
    have matchD : same s.core a d := w.elim (fun e i mi => e _ (core_mem mi)) And.left
    have eq := h.recognize mc md fun i m => (e i m).symm.trans (matchD i m)
    subst d
    exact w.imp (fun all i mi => all i (List.mem_append_right _ mi)) And.right
  intro w
  exact ⟨c,mc,w.imp (fun t i mi => (List.mem_append.mp mi).elim (e i) (t i)) (And.intro e)⟩

theorem Good.hole (h : Good s) (mc : c ∈ s.words) (e : same s.core a c)
    (pos : c s.j = true) (neg : a s.j = false) : s.output a = s.label c a := by
  apply Bool.eq_iff_iff.mpr
  have no : ¬ same s.tail a c := fun u => by
    have := u s.j List.mem_cons_self
    simp [pos,neg] at this
  simp [h.at_word mc e,no,pos,neg]


def holeAt (s : Bank) (c a : Env) := mix s.sel (assign c s.j false) a

theorem hole_core (h : Good s) (c a : Env) : same s.core (s.holeAt c a) c := by
  intro i m
  have ne : i ≠ s.j := fun e => h.out m (e.symm ▸ List.mem_cons_self)
  simp [holeAt,mix,core_mem m,assign,ne]

theorem hole_j (s : Bank) (c a : Env) : s.holeAt c a s.j = false := by
  simp [holeAt,mix,marker,assign]

theorem Good.load (h : Good s) (mc : c ∈ s.words) (pos : c s.j = true) (a : Env) :
    s.output (s.holeAt c a) = s.label c a :=
  (h.hole mc (hole_core h c a) pos (hole_j ..)).trans
    (h.localize c fun _ m => mix_right (h.disjoint m) ..)

theorem Good.address (h : Good s) (t : Env) :
    ∃ c ∈ s.words, c s.j = true ∧ s.label c = s.label t := by
  obtain ⟨c,m,e⟩ := h.fill [] (by simp) (Nat.zero_le _) (assign t s.j true)
  have diff : s.j ∉ s.tags :=
    (List.nodup_cons.mp (List.nodup_append.mp (List.nodup_append.mp h.nd).1).2.1).1
  refine ⟨c,m,(e s.j List.mem_cons_self).symm.trans (by simp [assign]),h.tag _ _ ?_⟩
  intro i mi
  exact (e _ (List.mem_cons_of_mem _ mi)).symm.trans (by
    simp [assign,show i ≠ s.j by rintro rfl; contradiction])

theorem guard_local (s : Bank) : within s.guard s.sel := by
  intro a b agree
  apply Bool.eq_iff_iff.mpr
  rw [guard_iff,guard_iff]
  exact ⟨fun ⟨c,m,e⟩ => ⟨_,m,fun v mv => (agree v mv).symm.trans (e v mv)⟩,
    fun ⟨c,m,e⟩ => ⟨_,m,fun v mv => (agree v mv).trans (e v mv)⟩⟩

theorem Good.base (h : Good s) {z : Env} (off : ∀ c, s.label c z = false)
    (a : Env) : s.output (mix s.sel a z) = s.guard a := by
  apply Bool.eq_iff_iff.mpr
  rw [output_iff,guard_iff]
  constructor
  · rintro ⟨c,m,yes|extra⟩
    · exact ⟨_,m,fun v mv => (mix_left mv ..).symm.trans (yes v mv)⟩
    have eq := h.localize c (a := mix s.sel a z) (b := z) fun i mi => mix_right (h.disjoint mi) ..
    have := extra.2.2.2
    rw [eq,off] at this
    contradiction
  rintro ⟨c,m,yes⟩
  exact ⟨_,m,.inl (fun v mv => (mix_left mv ..).trans (yes v mv))⟩

theorem Good.output_local (h : Good s) : within s.output s.tests := by
  intro a b agree
  have eq (c : Env) (us : List Var) (sub : us ⊆ s.sel) : same us a c ↔ same us b c := by
    have e (v) (m : v ∈ us) := agree v (List.mem_append_left _ (sub m))
    exact ⟨fun p v m => (e v m).symm.trans (p v m),fun p v m => (e v m).trans (p v m)⟩
  have bits (c) : s.label c a = s.label c b :=
    h.localize _ (fun v m => agree v (List.mem_append_right _ m))
  apply Bool.eq_iff_iff.mpr
  simp only [output_iff,eq _ _ (show s.sel ⊆ s.sel from fun _ x => x),
    eq _ _ (show s.core ⊆ s.sel from fun _ x => core_mem x),
    agree _ (List.mem_append_left _ (marker s)),bits]
end Bank
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector
