import HandlerSCTSelectTagCore

/-! Count decisions on data variables independently for each tag.
After the data variables are exhausted, the remaining tag-only roots
are closed under taking any nonconstant cofactor. -/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.SelectTag

abbrev Group := Word × List BDD

structure Bank (ts : List Var) where
  pure : List BDD
  nd : pure.Nodup
  red : ∀ d ∈ pure, Reduced d
  node : ∀ d ∈ pure, (Matching.label d).isSome
  small : ∀ d ∈ pure, ∀ v, Depends d v → v ∈ ts
  all : ∀ t, keys t = ts → mark t (.leaf true) ∈ pure
  closed : ∀ d ∈ pure, ∀ v b, (Matching.label (cofactor v b d)).isSome →
    cofactor v b d ∈ pure
  order : ts.Pairwise Before
  slots : Markers ts
  some : ts ≠ []

structure Good (ts : List Var) (g : Group) : Prop where
  full : keys g.1 = ts
  nd : g.2.Nodup
  ok : ∀ d ∈ g.2, Payload d

structure Clean (ts : List Var) (gs : List Group) : Prop where
  unique : (gs.map Prod.fst).Nodup
  good : ∀ g ∈ gs, Good ts g

def blocks (gs : List Group) := gs.flatMap fun g => g.2.map (mark g.1)
def prices (gs : List Group) (xs : List Var) :=
  (gs.map fun g => problem.cost g.2 xs).sum
def update (v : Var) (gs : List Group) :=
  gs.map fun g => (g.1,advance g.2 v)

variable {ts xs ys : List Var} {t u : Word} {v : Var} {d e : BDD}
  {ds es : List BDD} {gs : List Group} {g : Group} {B : Bank ts}

structure Stage (B : Bank ts) (gs : List Group) (ds : List BDD) : Prop where
  clean : Clean ts gs
  subset : B.pure ⊆ ds
  extra : blocks gs ⊆ ds
  cover : ∀ d ∈ ds, d ∈ B.pure ∨ d ∈ blocks gs ∨ d = .leaf false

theorem mem_blocks : e ∈ blocks gs ↔ ∃ g ∈ gs, ∃ d ∈ g.2, e = mark g.1 d := by
  simp [blocks,eq_comm]

theorem Good.sorted (h : Good ts g) (B : Bank ts) : Sorted g.1 := by
  rw [Sorted,h.full]
  exact ⟨B.order,B.slots⟩

theorem inactive (rd : Reduced d) (no : ¬ Depends d v) (b : Bool) :
    cofactor v b d = d :=
  cofactor_inactive rd (Bool.eq_false_iff.mpr (fun h =>
    no ((depends_iff rd v).mpr (of_decide_eq_true h)))) b

theorem no_leaf (v : Var) (b : Bool) : ¬ Depends (.leaf b) v := fun ⟨_,ne⟩ => ne rfl

theorem active_dep (rd : Reduced d) (on : active v d) : Depends d v :=
  (depends_iff rd v).mpr (of_decide_eq_true on)

theorem dep_node (dep : Depends d v) : (Matching.label d).isSome := by
  cases d with
  | leaf b => exact (no_leaf v b dep).elim
  | node => rfl

theorem Bank.no (B : Bank ts) (m : d ∈ B.pure) (pos : 0 < v.1) : ¬ Depends d v := by
  intro dep
  exact Nat.ne_of_gt pos (B.slots v (B.small d m v dep))

theorem Clean.next (h : Clean ts gs) (v : Var) : Clean ts (update v gs) := by
  refine ⟨by simpa [update,Function.comp_def] using h.unique,?_⟩
  intro g m
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp m
  have good := h.good a ha
  refine ⟨good.full,unique_list _,?_⟩
  intro e he
  obtain ⟨d,hd,b,rfl⟩ := (mem_advance (fun x hx => (good.ok x hx).red)).mp he
  exact (good.ok d hd).cut v b

theorem Stage.red (s : Stage B gs ds) (e) (m : e ∈ ds) : Reduced e := by
  rcases s.cover e m with h|h|rfl
  · exact B.red _ h
  · obtain ⟨u,hu,d,hd,rfl⟩ := mem_blocks.mp h
    exact mark_red ((s.clean.good _ hu).sorted B) ((s.clean.good _ hu).ok _ hd)
  · trivial

theorem Stage.next (s : Stage B gs ds) (pos : 0 < v.1) :
    Stage B (update v gs) (advance ds v) := by
  refine ⟨s.clean.next _,?_,?_,?_⟩
  · intro d h
    exact (mem_advance s.red).mpr ⟨d,s.subset h,false,(inactive (B.red d h) (B.no h pos) _).symm⟩
  · intro e h
    obtain ⟨u,hu,d,hd,rfl⟩ := mem_blocks.mp h
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hu
    have good := s.clean.good _ ha
    obtain ⟨w,hw,b,rfl⟩ := (mem_advance (fun w m => (good.ok w m).red)).mp hd
    exact (mem_advance s.red).mpr ⟨_,s.extra (mem_blocks.mpr ⟨_,ha,_,hw,rfl⟩),b,
      (mark_data (good.sorted B) (good.ok w hw) pos _).symm⟩
  · intro e h
    obtain ⟨a,ha,b,rfl⟩ := (mem_advance s.red).mp h
    rcases s.cover _ ha with h|h|rfl
    · exact .inl ((inactive (B.red _ h) (B.no h pos) b).symm ▸ h)
    · obtain ⟨u,hu,d,hd,rfl⟩ := mem_blocks.mp h
      have good := s.clean.good _ hu
      exact .inr (.inl (mem_blocks.mpr ⟨_,List.mem_map_of_mem hu,_,
        (mem_advance (fun w m => (good.ok w m).red)).mpr ⟨_,hd,b,rfl⟩,
        mark_data (good.sorted B) (good.ok _ hd) pos b⟩))
    · exact .inr (.inr (inactive (d := .leaf false) trivial (no_leaf v false) b))

def level (gs : List Group) (v : Var) :=
  gs.flatMap fun g => (g.2.filter (active v)).map (mark g.1)

theorem mem_level :
    e ∈ level gs v ↔ ∃ g ∈ gs, ∃ d ∈ g.2, active v d ∧ e = mark g.1 d := by
  simp only [level,List.mem_flatMap,List.mem_map,List.mem_filter,and_assoc]
  constructor <;> rintro ⟨g,m,d,h,a,e⟩ <;> exact ⟨g,m,d,h,a,e.symm⟩

theorem len_eq {α : Type} [DecidableEq α] {as bs : List α} (na : as.Nodup) (nb : bs.Nodup)
    (mem : ∀ a, a ∈ as ↔ a ∈ bs) : as.length = bs.length :=
  Nat.le_antisymm (size_le na fun a => (mem a).mp) (size_le nb fun a => (mem a).mpr)

theorem active_ne (p : Payload d) (on : active v d) : d ≠ .leaf false := by
  have dep := active_dep p.red on
  rintro rfl
  exact no_leaf _ _ dep

theorem Clean.level_nd (h : Clean ts gs) (v : Var) : (level gs v).Nodup := by
  induction gs with
  | nil => simp [level]
  | cons g gs ih =>
    have head := h.good _ List.mem_cons_self
    have away := List.nodup_cons.mp h.unique
    have tail : Clean ts gs :=
      ⟨away.2,fun u m => h.good u (List.mem_cons_of_mem _ m)⟩
    rw [level,List.flatMap_cons,List.nodup_append]
    refine ⟨List.pairwise_map.mpr ((head.nd.filter _).imp fun ne eq =>
      ne (mark_payload g.1 eq)),ih tail,?_⟩
    rintro a ha _ hb rfl
    obtain ⟨u,hu,eu⟩ := List.mem_map.mp ha
    obtain ⟨mu,on⟩ := List.mem_filter.mp hu
    obtain ⟨y,hy,z,mz,act,ey⟩ := mem_level.mp hb
    have good := tail.good _ hy
    have len : g.1.length = y.1.length := by
      simpa [keys] using congrArg List.length (head.full.trans good.full.symm)
    have eq := mark_inj len (active_ne (head.ok _ mu) on)
      (active_ne (good.ok _ mz) act) (eu.trans ey)
    exact away.1 (List.mem_map.mpr ⟨_,hy,eq.1.symm⟩)

theorem Stage.charge (s : Stage B gs ds) (nd : ds.Nodup) (pos : 0 < v.1) :
    (ds.filter (active v)).length = (level gs v).length := by
  apply len_eq (nd.filter _) (s.clean.level_nd _)
  intro d
  rw [List.mem_filter,mem_level]
  constructor
  · rintro ⟨hd,on⟩
    have dep := active_dep (s.red d hd) on
    rcases s.cover _ hd with h|h|rfl
    · exact (B.no h pos dep).elim
    · obtain ⟨g,hg,y,hy,rfl⟩ := mem_blocks.mp h
      have a := s.clean.good g hg
      rw [mark_active (a.sorted B) (a.ok _ hy) pos] at on
      exact ⟨_,hg,_,hy,on,rfl⟩
    · exact (no_leaf _ _ dep).elim
  · rintro ⟨g,hg,y,hy,on,rfl⟩
    have a := s.clean.good g hg
    exact ⟨s.extra (mem_blocks.mpr ⟨_,hg,_,hy,rfl⟩),
      (mark_active (a.sorted B) (a.ok _ hy) pos).trans on⟩

theorem sum_step (gs : List Group) (v : Var) (ys : List Var) :
    prices gs (v::ys) = (level gs v).length + prices (update v gs) ys := by
  induction gs with
  | nil => simp [prices,level,update]
  | cons g gs ih =>
    simp only [prices,level,update,List.map_cons,List.sum_cons,List.flatMap_cons,
      List.length_append,List.length_map,Problem.cost,problem_step] at ih ⊢
    omega

open Matching

theorem paid_dep (red : ∀ d ∈ ds, Reduced d) (m : d ∈ paid ds xs) :
    ∃ v ∈ xs, Depends d v := by
  induction xs generalizing ds with
  | nil => contradiction
  | cons v xs ih =>
    rcases List.mem_append.mp m with h|h
    · obtain ⟨a,b⟩ := List.mem_filter.mp h
      exact ⟨_,List.mem_cons_self,active_dep (red _ a) b⟩
    have rd (e) (he : e ∈ advance ds v) : Reduced e := by
      obtain ⟨_,hm,_,rfl⟩ := (mem_advance red).mp he
      exact cofactor_reduced _ _ (red _ hm)
    obtain ⟨w,hw,dep⟩ := ih rd h
    exact ⟨w,List.mem_cons_of_mem _ hw,dep⟩

theorem paid_nd (h : Live ds xs) : (paid ds xs).Nodup := by
  induction xs generalizing ds with
  | nil => exact .nil
  | cons v xs ih =>
    rw [paid,List.nodup_append]
    refine ⟨h.nd.filter _,ih h.step,?_⟩
    rintro e he _ m rfl
    obtain ⟨a,b⟩ := List.mem_filter.mp he
    have dep := active_dep (h.red _ a) b
    have off (es : List BDD) (zs : List Var) (g : Live es zs) (u : e ∈ paid es zs) :
        v ∈ zs := by
      induction zs generalizing es with
      | nil => contradiction
      | cons w zs tail =>
        rcases List.mem_append.mp u with here|later
        · exact (g.support v).mpr ⟨_,(List.mem_filter.mp here).1,dep⟩
        exact List.mem_cons_of_mem _ (tail _ g.step later)
    exact (List.nodup_cons.mp h.once).1 (off _ _ h.step m)

private theorem paid_pure (B : Bank ts) (h : Live ds xs)
    (sub : ∀ d ∈ ds, (label d).isSome → d ∈ B.pure) :
    paid ds xs ⊆ B.pure := by
  induction xs generalizing ds with
  | nil => simp [paid]
  | cons v xs ih =>
    intro e m
    rcases List.mem_append.mp m with here|later
    · obtain ⟨a,b⟩ := List.mem_filter.mp here
      exact sub _ a (dep_node (active_dep (h.red _ a) b))
    refine ih h.step ?_ later
    intro d hd node
    obtain ⟨a,ma,b,rfl⟩ := (mem_advance h.red).mp hd
    cases a with
    | leaf c =>
      rw [inactive (h.red _ ma) (no_leaf v c) b] at node
      contradiction
    | node => exact B.closed _ (sub _ ma rfl) _ _ node

theorem Stage.done (s : Stage B gs ds) (h : Live ds ys) (tag : Markers ys) :
    problem.cost ds ys = B.pure.length := by
  have sub : ∀ d ∈ ds, (label d).isSome → d ∈ B.pure := by
    intro d m node
    rcases s.cover _ m with a|pre|rfl
    · exact a
    · obtain ⟨g,hg,e,he,rfl⟩ := mem_blocks.mp pre
      have a := s.clean.good _ hg
      have p := a.ok _ he
      cases e with
      | leaf b =>
        cases b with
        | true => exact B.all _ a.full
        | false => rw [mark_zero] at node; contradiction
      | node v l r stamp =>
        have dep := (depends_node p.red v).mpr (.inl rfl)
        have lifted := (mark_dep (a.sorted B) p (by simp) v).mpr (.inr dep)
        have z := tag _ ((h.support _).mpr ⟨_,m,lifted⟩)
        exact (Nat.ne_of_gt (p.pos _ dep) z).elim
    · contradiction
  rw [← paid_length]
  exact Nat.le_antisymm (size_le (paid_nd h) (paid_pure B h sub))
    (size_le B.nd (fun _ m => (paid_root h (s.subset m) (B.node _ m)).1))

theorem Stage.cost (s : Stage B gs ds) (h : Live ds (xs ++ ys)) (data : Data xs)
    (tag : Markers ys) :
    problem.cost ds (xs ++ ys) = prices gs xs + B.pure.length := by
  induction xs generalizing ds gs with
  | nil =>
    have zero (gs : List Group) : prices gs [] = 0 := by
      induction gs <;> simp_all [prices,Problem.cost]
    rw [zero,Nat.zero_add]
    exact s.done h tag
  | cons v xs ih =>
    have pos := data v List.mem_cons_self
    have step := ih (s.next pos) h.step (fun _ m => data _ (List.mem_cons_of_mem _ m))
    simp only [List.cons_append,Problem.cost,problem_step,step,s.charge h.nd pos,sum_step,Nat.add_assoc]

#print axioms Stage.cost
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.SelectTag
