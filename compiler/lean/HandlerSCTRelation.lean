import HandlerSCTOrderedRoots
import HandlerSCTSearch

/-!
One ROBDD per (source, destination, width). A graph is a conjunction
of its slot/arc variables. A set of graphs is their disjunction.
Variables describe permitted arcs, so a valuation need not be one-hot.
Singleton permissions recover exact membership. Arbitrary permissions
allow composition and the failing-cycle test to work on whole sets.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD

structure Key where
  src : String
  dst : String
  width : Nat
  deriving DecidableEq, Hashable, Repr

def key (g : Graph) : Key := ⟨g.src,g.dst,g.arcs.length⟩

structure Table where
  manager : Manager
  data : Std.HashMap Key BDD

def Table.root (s : Table) (k : Key) : BDD := s.data.getD k (.leaf false)

def MemberAt (order : Layout) (s : Table) (g : Graph) : Prop :=
  eval (s.root (key g)) (order.pull fun x => decide (g.arcs[x.1]? = some x.2)) = true

variable {order : Layout}

instance (s : Table) (g : Graph) : Decidable (MemberAt order s g) := by unfold MemberAt; infer_instance

abbrev Member := MemberAt Layout.natural

def satisfies (v : Var → Bool) (g : Graph) :=
  Accept (fun i a => v (i,a)) 0 g.arcs

structure Represents (order : Layout) (s : Table) (p : Graph → Prop) : Prop where
  good : Good s.manager
  reduced : ∀ k, Reduced (s.root k)
  query : ∀ k v, eval (s.root k) (order.pull v) = true ↔
    ∃ g, p g ∧ key g = k ∧ satisfies v g

variable {s t : Table} {p q : Graph → Prop} {g : Graph}

theorem Represents.mem (h : Represents order s p) (g : Graph) : MemberAt order s g ↔ p g := by
  rw [MemberAt,h.query]
  constructor
  · rintro ⟨b,hb,eq,hit⟩
    have len := congrArg Key.width eq
    have same := (exact_iff g.arcs b.arcs len).mp hit
    have bg : b = g := by
      cases b; cases g
      simp [key] at eq
      exact Graph.mk.injEq .. |>.mpr ⟨eq.1,eq.2.1,same⟩
    exact bg ▸ hb
  · exact fun hg => ⟨g,hg,rfl,(exact_iff g.arcs g.arcs rfl).mpr rfl⟩

theorem Represents.congr (h : Represents order s p) (eq : ∀ g, p g ↔ q g) :
    Represents order s q := ⟨h.good,h.reduced,by simp only [h.query,eq,implies_true]⟩

def ValidAt (order : Layout) (s : Table) : Prop := Represents order s (MemberAt order s)

abbrev Valid := ValidAt Layout.natural

theorem Represents.valid (h : Represents order s p) : ValidAt order s :=
  h.congr fun g => (h.mem g).symm

def start : Table := ⟨empty,∅⟩

theorem start_ok (order : Layout) : Represents order start (fun _ => False) := by
  refine ⟨empty_good,fun k => ?_,fun k v => ?_⟩ <;>
    simp [Table.root,start,Std.HashMap.getD_eq_getD_getElem?,Reduced,eval]

private theorem missing (h : k ∉ s.data.keys) : s.root k = .leaf false :=
  Std.HashMap.getD_eq_fallback (fun hit => h (Std.HashMap.mem_keys.mpr hit))

private theorem present (h : MemberAt order s g) : key g ∈ s.data.keys := by
  by_cases hit : key g ∈ s.data.keys
  · exact hit
  · rw [MemberAt, missing hit, eval] at h
    contradiction

/-- Both lists of keys are needed because a missing bucket denotes false. -/
def same (s t : Table) : Bool :=
  (s.data.keys ++ t.data.keys).all fun k => decide (s.root k = t.root k)

theorem same_iff (hs : ValidAt order s) (ht : ValidAt order t) :
    same s t = true ↔ ∀ g, MemberAt order s g ↔ MemberAt order t g := by
  simp only [same,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro eq g
    constructor
    · intro h
      rw [MemberAt, ← eq (key g) (List.mem_append_left _ (present h))]
      exact h
    · intro h
      rw [MemberAt, eq (key g) (List.mem_append_right _ (present h))]
      exact h
  · intro eq k _
    apply canonical (hs.reduced k) (ht.reduced k)
    intro v
    obtain ⟨f,rfl⟩ := order.surjective v
    exact Bool.eq_iff_iff.mpr (by simp only [hs.query,ht.query,eq])

def allSafe (order : Layout) (s : Table) : Bool :=
  s.data.keys.all fun k => if k.src = k.dst then safeAt order k.width (s.root k) else true

theorem allSafe_iff (hs : ValidAt order s) :
    allSafe order s = true ↔ ∀ g, MemberAt order s g → passes g = true := by
  simp only [allSafe,List.all_eq_true,← Frontier.check_eq,Frontier.check]
  constructor
  · intro ok g hg
    split
    · rename_i loop
      have h := ok (key g) (present hg)
      rw [if_pos (show (key g).src = (key g).dst from loop),safeAt_iff] at h
      rw [Bool.not_eq_true']
      apply Bool.eq_false_iff.mpr
      intro bad
      obtain ⟨r,hr⟩ := (bad_iff _).mp bad
      exact h r ((hs.query _ _).mpr ⟨g,hg,rfl,hr⟩)
    · rfl
  · intro ok k _
    split
    · rename_i loop
      rw [safeAt_iff]
      intro r bad
      obtain ⟨g,hg,rfl,hr⟩ := (hs.query _ _).mp bad
      have h := ok g hg
      rw [if_pos (show g.src = g.dst from loop),Bool.not_eq_true'] at h
      exact Bool.false_ne_true (h.symm.trans ((bad_iff _).mpr ⟨r,hr⟩))
    · rfl

private abbrev Build := Manager → BDD × Manager

/-- The builder only adds paths to one endpoint/width bucket. -/
private structure Builds (order : Layout) (k : Key) (b : Build) (p : Graph → Prop) : Prop where
  bucket : ∀ g, p g → key g = k
  run : ∀ m, Good m → Good (b m).2 ∧ Reduced (b m).1 ∧
    ∀ v, eval (b m).1 (order.pull v) = true ↔ ∃ g, p g ∧ satisfies v g

private def add (s : Table) (k : Key) (b : Build) : Table :=
  let extra := b s.manager
  let out := combine false (s.root k) extra.1 extra.2
  ⟨out.2,s.data.insert k out.1⟩

private theorem add_spec (hs : Represents order s p) (h : Builds order k b q) :
    Represents order (add s k b) (fun g => p g ∨ q g) := by
  obtain ⟨good,red,truth⟩ := h.run _ hs.good
  obtain ⟨ok,reduced,joined⟩ := combine_spec false (hs.reduced k) red good
  have root (j : Key) : (add s k b).root j = if k = j then
      (combine false (s.root k) (b s.manager).1 (b s.manager).2).1 else s.root j := by
    simp only [Table.root,add,Std.HashMap.getD_insert,beq_iff_eq]
  refine ⟨ok,fun j => ?_,fun j v => ?_⟩
  · rw [root]
    split
    · exact reduced
    · exact hs.reduced _
  · rw [root]
    by_cases eq : k = j
    · subst j
      simp only [if_true,joined,Bool.false_eq_true,if_false,Bool.or_eq_true,hs.query,truth]
      constructor
      · rintro (⟨g,hg,eq,sat⟩ | ⟨g,hg,sat⟩)
        · exact ⟨g,.inl hg,eq,sat⟩
        · exact ⟨g,.inr hg,h.bucket g hg,sat⟩
      · rintro ⟨g,hg|hg,eq,sat⟩
        · exact .inl ⟨g,hg,eq,sat⟩
        · exact .inr ⟨g,hg,sat⟩
    · rw [if_neg eq,hs.query]
      constructor
      · rintro ⟨g,hg,e,sat⟩
        exact ⟨g,.inl hg,e,sat⟩
      · rintro ⟨g,hg|hg,e,sat⟩
        · exact ⟨g,hg,e,sat⟩
        · exact False.elim (eq ((h.bucket g hg).symm.trans e))

private def labels (order : Layout) (i : Nat) : List Arc → List Var
  | [] => []
  | a :: xs => (order.encode i,a) :: labels order (i+1) xs

private theorem label_levels (order : Layout) (i : Nat) (xs : List Arc) :
    let levels := (labels order i xs).map Prod.fst
    levels.Nodup ∧ ∀ k ∈ levels, i ≤ order.decode k := by
  induction xs generalizing i with
  | nil => simp [labels]
  | cons a xs ih =>
    obtain ⟨nd,above⟩ := ih (i+1)
    simp only [labels,List.map_cons,List.nodup_cons]
    refine ⟨⟨?_,nd⟩,?_⟩
    · intro hit
      have h := above _ hit
      rw [Layout.decode_encode] at h
      exact Nat.not_succ_le_self i h
    · intro k hk
      rcases List.mem_cons.mp hk with rfl | rest
      · simp
      · exact Nat.le_of_succ_le (above k rest)

private def byLevel (x y : Var) := decide (x.1 ≤ y.1)

private theorem sorted_labels (order : Layout) (i : Nat) (xs : List Arc) :
    ((labels order i xs).mergeSort byLevel).Pairwise Before := by
  let vs := labels order i xs
  have perm := List.mergeSort_perm vs byLevel
  have nd := (perm.symm.map Prod.fst).nodup (label_levels order i xs).1
  have ne := List.pairwise_map.mp nd
  have le := List.pairwise_mergeSort (le := byLevel)
    (by simp [byLevel]; omega) (by simp [byLevel]; omega) vs
  exact (le.and ne).imp fun h => .inl (Nat.lt_of_le_of_ne (of_decide_eq_true h.1) h.2)

/-- A singleton has one positive literal per slot. Build the sorted
chain from the last physical level up, interning each node once. -/
private def chain (vs : List Var) (m : Manager) : BDD × Manager :=
  vs.foldr (fun x rest => intern (mk x (.leaf false) rest.1) rest.2) (.leaf true,m)

private theorem chain_spec (vs : List Var) (m : Manager) (ok : Good m)
    (sorted : vs.Pairwise Before) :
    Good (chain vs m).2 ∧ Reduced (chain vs m).1 ∧
    (∀ u, (∀ x ∈ vs, Before u x) → After u (chain vs m).1) ∧
    ∀ f, eval (chain vs m).1 f = vs.all f := by
  induction vs with
  | nil => exact ⟨ok,trivial,fun _ _ => trivial,fun _ => rfl⟩
  | cons x vs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    obtain ⟨good,red,later,truth⟩ := ih tail
    have ax := later _ head
    have step : chain (x::vs) m = intern (mk x (.leaf false) (chain vs m).1) (chain vs m).2 := rfl
    rw [step,intern_eq _ good]
    exact ⟨intern_good _ good,mk_reduced trivial red trivial ax,
      fun u before => after_mk (before _ List.mem_cons_self) trivial ax,
      fun f => by rw [eval_mk,truth,List.all_cons]; cases f x <;> rfl⟩

private def word (order : Layout) (i : Nat) (xs : List Arc) : Build :=
  chain ((labels order i xs).mergeSort byLevel)

private theorem labels_spec (order : Layout) (i : Nat) (xs : List Arc) (v : Var → Bool) :
    (labels order i xs).all (order.pull v) = true ↔ Accept (fun j a => v (j,a)) i xs := by
  induction xs generalizing i with
  | nil => simp [labels,Accept]
  | cons a xs ih =>
    rw [labels,List.all_cons,Bool.and_eq_true,ih,Accept]
    simp [Layout.pull]

private theorem word_spec (order : Layout) (i : Nat) (xs : List Arc) (m : Manager) (ok : Good m) :
    Good (word order i xs m).2 ∧ Reduced (word order i xs m).1 ∧
    ∀ v, eval (word order i xs m).1 (order.pull v) = true ↔ Accept (fun j a => v (j,a)) i xs := by
  obtain ⟨good,red,_,truth⟩ := chain_spec _ m ok (sorted_labels order i xs)
  refine ⟨good,red,fun v => ?_⟩
  rw [word,truth,(List.mergeSort_perm _ _).all_eq,labels_spec]

private theorem single (order : Layout) (a : Graph) :
    Builds order (key a) (word order 0 a.arcs) (fun g => g = a) := by
  refine ⟨fun g eq => congrArg key eq, fun m h => ?_⟩
  obtain ⟨ok,red,truth⟩ := word_spec order 0 a.arcs m h
  exact ⟨ok,red,fun v => by simpa [satisfies] using truth v⟩

private theorem image (a : Graph) (hs : ValidAt order s) (k : Key) :
    Builds order { k with src := a.src } (substitute (rename a) (s.root k))
      (fun g => ∃ b, MemberAt order s b ∧ key b = k ∧ compose a b = g) := by
  constructor
  · rintro g ⟨b,_,rfl,rfl⟩
    simp [compose,key]
  intro m h
  obtain ⟨ok,red,truth⟩ := substitute_spec (rename a) (s.root k) h
  refine ⟨ok,red,fun v => ?_⟩
  rw [truth]
  have change : (rename a).value (order.pull v) =
      order.pull (fun x => v (x.1,follow a.arcs x.2)) := rfl
  rw [change,hs.query]
  constructor
  · rintro ⟨b,hb,e,sat⟩
    exact ⟨compose a b,⟨b,hb,e,rfl⟩,(Accept.map_iff _ _ _ _).mpr sat⟩
  · rintro ⟨_,⟨b,hb,e,rfl⟩,sat⟩
    exact ⟨b,hb,e,(Accept.map_iff _ _ _ _).mp sat⟩

/-- Read the old roots while threading a single manager through the
updates. Different intermediate functions may now share a destination. -/
private def images (a : Graph) (data : Std.HashMap Key BDD) (t : Table) : List Key → Table
  | [] => t
  | k :: ks =>
    let next := if a.dst = k.src then
      add t { k with src := a.src } (substitute (rename a) (data.getD k (.leaf false)))
    else t
    images a data next ks

private theorem images_spec (a : Graph) (hs : ValidAt order s) (ht : Represents order t p)
    (ks : List Key) :
    Represents order (images a s.data t ks) (fun g =>
      p g ∨ ∃ b, MemberAt order s b ∧ key b ∈ ks ∧ a.dst = b.src ∧ compose a b = g) := by
  induction ks generalizing t p with
  | nil =>
    rw [images]
    exact ht.congr (by simp)
  | cons k ks ih =>
    rw [images]
    split
    · rename_i ends
      apply (ih (add_spec ht (image a hs k))).congr
      intro g
      constructor
      · rintro ((old|⟨b,hb,e,eq⟩)|⟨b,hb,hit,matchEnd,eq⟩)
        · exact .inl old
        · subst k
          exact .inr ⟨b,hb,List.mem_cons_self,ends,eq⟩
        · exact .inr ⟨b,hb,.tail _ hit,matchEnd,eq⟩
      · rintro (old|⟨b,hb,hit,matchEnd,eq⟩)
        · exact .inl (.inl old)
        rcases List.mem_cons.mp hit with e | rest
        · exact .inl (.inr ⟨b,hb,e,eq⟩)
        · exact .inr ⟨b,hb,rest,matchEnd,eq⟩
    · rename_i miss
      apply (ih ht).congr
      intro g
      apply or_congr Iff.rfl
      constructor
      · rintro ⟨b,hb,hit,matchEnd,eq⟩
        exact ⟨b,hb,.tail _ hit,matchEnd,eq⟩
      · rintro ⟨b,hb,hit,matchEnd,eq⟩
        rcases List.mem_cons.mp hit with e | rest
        · subst k
          exact False.elim (miss matchEnd)
        · exact ⟨b,hb,rest,matchEnd,eq⟩

def extend (order : Layout) (a : Graph) (s : Table) :=
  images a s.data (add s (key a) (word order 0 a.arcs)) s.data.keys

theorem extend_spec (a : Graph) (hs : ValidAt order s) : Represents order (extend order a s)
    (fun g => MemberAt order s g ∨ g = a ∨ ∃ b, MemberAt order s b ∧ a.dst = b.src ∧ compose a b = g) := by
  apply (images_spec a hs (add_spec hs (single order a)) s.data.keys).congr
  intro g
  rw [or_assoc]
  apply or_congr Iff.rfl
  apply or_congr Iff.rfl
  exact ⟨fun ⟨b,hb,_,e,eq⟩ => ⟨b,hb,e,eq⟩,fun ⟨b,hb,e,eq⟩ => ⟨b,hb,present hb,e,eq⟩⟩

def engine : Engine Table where
  ok := Valid
  mem := Member
  empty := start
  extend := extend Layout.natural
  same := same
  safe := allSafe Layout.natural
  init := (start_ok Layout.natural).valid
  absent g := ((start_ok Layout.natural).mem g).mp
  step a _ hs := (extend_spec a hs).valid
  step_iff a _ hs := (extend_spec a hs).mem
  same_iff _ _ := same_iff
  safe_iff _ := allSafe_iff

#print axioms extend_spec
#print axioms allSafe_iff
#print axioms same_iff
end Risp.HandlerGroup.SizeChange.ROBDD
