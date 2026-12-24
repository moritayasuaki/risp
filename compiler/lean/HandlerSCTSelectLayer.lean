import HandlerSCTSingleCompose
import HandlerSCTSingleGuard

/-! Extensional layer counts for the executable ROBDD cost. -/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector
abbrev Env := Var → Bool
abbrev Fn := Env → Bool

def mix (xs : List Var) (a b : Env) : Env := fun v => if v ∈ xs then a v else b v
def same (xs : List Var) (a b : Env) := ∀ v ∈ xs, a v = b v
def slice (f : Fn) (xs : List Var) (a : Env) : Fn := fun b => f (mix xs a b)
def uses (f : Fn) (v : Var) := ∃ a, f (assign a v false) ≠ f (assign a v true)
def within (f : Fn) (xs : List Var) := ∀ ⦃a b⦄, same xs a b → f a = f b
def cube : List Var → List Env
  | [] => [fun _ => false]
  | v::vs => (cube vs).flatMap fun a => [assign a v false,assign a v true]

variable {xs ys : List Var} {v : Var} {a b : Env} {f : Fn}

theorem cube_length (xs : List Var) : (cube xs).length = 2^xs.length := by
  have len (vs : List Env) (w : Var) :
      (vs.flatMap fun a => [assign a w false,assign a w true]).length = vs.length * 2 := by
    induction vs with
    | nil => rfl
    | cons a vs ih => simp only [List.flatMap_cons,List.length_append,ih,List.length_cons,
        List.length_nil,Nat.succ_mul]; omega
  induction xs with
  | nil => rfl
  | cons v vs ih => rw [cube,len,ih,List.length_cons,Nat.pow_succ]

theorem cube_all (xs : List Var) (a : Env) : ∃ b ∈ cube xs, same xs a b := by
  induction xs with
  | nil => exact ⟨_,List.mem_cons_self,by simp [same]⟩
  | cons v vs ih =>
    obtain ⟨b,hb,agree⟩ := ih
    refine ⟨assign b v (a v),List.mem_flatMap.mpr ⟨b,hb,by cases a v <;> simp⟩,?_⟩
    intro w m
    by_cases e : w = v
    · simp [e,assign]
    simp [assign,e,agree w ((List.mem_cons.mp m).resolve_left e)]

theorem cube_off (h : a ∈ cube xs) (m : v ∉ xs) : a v = false := by
  induction xs generalizing a with
  | nil => obtain rfl := List.mem_singleton.mp h; rfl
  | cons w ws ih =>
    obtain ⟨b,mem,t⟩ := List.mem_flatMap.mp h
    simp only [List.mem_cons,not_or] at m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl|rfl <;> simp [assign,m.1,ih mem m.2]

theorem cube_ext (ha : a ∈ cube xs) (hb : b ∈ cube xs) (eq : same xs a b) : a = b := by
  funext v
  by_cases m : v ∈ xs
  · exact eq _ m
  rw [cube_off ha m,cube_off hb m]

theorem cube_nd (h : xs.Nodup) : (cube xs).Nodup := by
  induction xs with
  | nil => simp [cube]
  | cons v vs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp h
    have inj {a b : Env} {x y} (ha : a ∈ cube vs) (hb : b ∈ cube vs)
        (eq : assign a v x = assign b v y) : a = b := by
      apply cube_ext ha hb
      intro w m
      have ne : w ≠ v := fun e => fresh (e ▸ m)
      simpa [assign,ne] using congrFun eq w
    suffices ∀ bs : List Env, bs ⊆ cube vs → bs.Nodup →
        (bs.flatMap fun a => [assign a v false,assign a v true]).Nodup from
      this _ (by exact fun _ x => x) (ih nd)
    intro bs
    induction bs with
    | nil => simp
    | cons a bs ib =>
      intro sub un
      obtain ⟨mem,s⟩ := List.cons_subset.mp sub
      obtain ⟨no,rest⟩ := List.nodup_cons.mp un
      rw [List.flatMap_cons]
      refine List.nodup_append.mpr ⟨?_,ib s rest,?_⟩
      · have diff : assign a v false ≠ assign a v true := fun e => by
          have := congrFun e v
          simp [assign] at this
        simp [diff]
      intro x hx y hy eq
      obtain ⟨b,hb,t⟩ := List.mem_flatMap.mp hy
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hx t
      rcases hx with rfl|rfl <;> rcases t with rfl|rfl <;>
        exact no (inj mem (s hb) eq ▸ hb)

theorem slice_eq (eq : same xs a b) (f : Fn) : slice f xs a = slice f xs b := by
  funext z
  apply congrArg f
  funext v
  by_cases m : v ∈ xs <;> simp [mix,m]; exact eq v m

open Classical in
noncomputable def layer (fs : List Fn) (xs : List Var) (v : Var) : List Fn :=
  ((fs.flatMap fun f => (cube xs).map (slice f xs)).filter fun g => decide (uses g v)).eraseDups

variable {g : Fn} {fs : List Fn}

theorem erase_nd {α : Type} [DecidableEq α] (l : List α) : l.eraseDups.Nodup := by
  match l with
  | [] => simp
  | d :: rest =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups],erase_nd _⟩
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem layer_nd (fs xs v) : (layer fs xs v).Nodup := by
  classical
  exact erase_nd _

theorem layer_mem : g ∈ layer fs xs v ↔ (∃ f ∈ fs, ∃ a, g = slice f xs a) ∧ uses g v := by
  classical
  simp only [layer,List.mem_eraseDups,List.mem_filter,List.mem_flatMap,List.mem_map,
    decide_eq_true_eq]
  constructor
  · rintro ⟨⟨f,m,a,_,rfl⟩,u⟩
    exact ⟨⟨_,m,_,rfl⟩,u⟩
  · rintro ⟨⟨f,m,a,rfl⟩,u⟩
    obtain ⟨b,mb,e⟩ := cube_all xs a
    exact ⟨⟨_,m,b,mb,(slice_eq e f).symm⟩,u⟩

theorem singleton : g ∈ layer [f] xs v ↔ (∃ a, g = slice f xs a) ∧ uses g v := by
  simp [layer_mem]

noncomputable def sum (fs : List Fn) : List Var → List Var → Nat
  | _, [] => 0
  | pre, v::vs => (layer fs pre v).length + sum fs (v::pre) vs

noncomputable def price (fs : List Fn) (xs : List Var) := sum fs [] xs


theorem mapped {α β : Type} {l : List α} (nd : l.Nodup) (u : α → β)
    (inj : ∀ a ∈ l, ∀ b ∈ l, u a = u b → a = b) : (l.map u).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨no,rest⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih rest (fun a ha b hb => inj a (by simp [ha]) b (by simp [hb]))⟩
    intro h
    obtain ⟨y,m,e⟩ := List.mem_map.mp h
    exact no ((inj y (by simp [m]) x List.mem_cons_self e) ▸ m)

theorem fit {α β : Type} {l : List α} {r : List β} (nd : l.Nodup) (u : α → β)
    (mem : ∀ a ∈ l, u a ∈ r)
    (inj : ∀ a ∈ l, ∀ b ∈ l, u a = u b → a = b) : l.length ≤ r.length := by
  classical
  rw [← List.length_map (as := l) u]
  apply size_le (mapped nd u inj)
  intro z m
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp m
  exact mem x h

theorem cover {α β : Type} [Inhabited β] {l : List α} {r : List β} (nd : l.Nodup)
    (rel : α → β → Prop) (exists' : ∀ a ∈ l, ∃ b ∈ r, rel a b)
    (inj : ∀ a ∈ l, ∀ c ∈ l, ∀ b, rel a b → rel c b → a = c) : l.length ≤ r.length := by
  classical
  let u (a : α) := if h : a ∈ l then (exists' a h).choose else default
  have ok (a) (m : a ∈ l) : u a ∈ r ∧ rel a (u a) := by
    simp only [u,dif_pos m]
    exact (exists' a m).choose_spec
  refine fit nd u (fun a m => (ok a m).1) ?_
  intro a ma c mc e
  exact inj a ma c mc _ (ok a ma).2 (e.symm ▸ (ok c mc).2)

structure Tracks (ds : List BDD) (fs : List Fn) (pre : List Var) : Prop where
  nd : ds.Nodup
  red : ∀ d ∈ ds, Reduced d
  eq : ∀ g, (∃ d ∈ ds, g = eval d) ↔ ∃ f ∈ fs, ∃ a, g = slice f pre a

variable {ds : List BDD}

theorem Tracks.step (t : Tracks ds fs xs) (out : v ∉ xs) :
    Tracks (advance ds v) fs (v::xs) := by
  have stepEval (d) (m : d ∈ ds) (f a) (e : eval d = slice f xs a) (b) :
      eval (cofactor v b d) = slice f (v::xs) (assign a v b) := by
    funext y
    rw [cofactor_eval _ _ (t.red _ m),e]
    apply congrArg f
    funext w
    by_cases ne : w = v
    · subst w; simp [mix,assign,out]
    simp [mix,assign,ne]
  refine ⟨unique_list _,?_,?_⟩
  · intro e h
    obtain ⟨d,m,b,rfl⟩ := (mem_advance t.red).mp h
    exact cofactor_reduced _ _ (t.red _ m)
  intro g
  constructor
  · rintro ⟨e,h,rfl⟩
    obtain ⟨d,m,b,rfl⟩ := (mem_advance t.red).mp h
    obtain ⟨f,mf,a,eq⟩ := (t.eq _).mp ⟨_,m,rfl⟩
    exact ⟨_,mf,_,stepEval d m f a eq b⟩
  · rintro ⟨f,m,a,rfl⟩
    obtain ⟨d,h,eq⟩ := (t.eq _).mpr ⟨_,m,a,rfl⟩
    have e : assign a v (a v) = a := by funext x; by_cases h : x = v <;> simp [assign,h]
    refine ⟨_,(mem_advance t.red).mpr ⟨_,h,a v,rfl⟩,?_⟩
    simpa only [e] using (stepEval d h f a eq.symm (a v)).symm

theorem Tracks.charge (t : Tracks ds fs xs) (v : Var) :
    (layer fs xs v).length = (ds.filter (active v)).length := by
  classical
  have on (d) (h : d ∈ ds) : active v d = true ↔ uses (eval d) v :=
    (decide_eq_true_iff).trans (depends_iff (t.red d h) v).symm
  apply Nat.le_antisymm
  · rw [← List.length_map (as := ds.filter (active v)) eval]
    apply size_le (layer_nd ..)
    intro g m
    obtain ⟨exists',u⟩ := layer_mem.mp m
    obtain ⟨d,h,rfl⟩ := (t.eq _).mpr exists'
    exact List.mem_map.mpr ⟨d,List.mem_filter.mpr ⟨h,(on d h).mpr u⟩,rfl⟩
  apply fit (t.nd.filter _) eval
  · intro d h
    obtain ⟨m,u⟩ := List.mem_filter.mp h
    exact layer_mem.mpr ⟨(t.eq _).mp ⟨d,m,rfl⟩,(on d m).mp u⟩
  intro d m e n eq
  exact canonical (t.red d (List.mem_filter.mp m).1) (t.red e (List.mem_filter.mp n).1)
    (congrFun eq)

theorem Tracks.sum_eq (t : Tracks ds fs xs) (ys : List Var) (nd : (ys ++ xs).Nodup) :
    sum fs xs ys = problem.cost ds ys := by
  induction ys generalizing xs ds with
  | nil => rfl
  | cons v vs ih =>
    have ok := List.nodup_cons.mp nd
    have rest : (vs ++ v::xs).Nodup := List.perm_middle.symm.nodup nd
    simp only [sum,Problem.cost,problem_step,t.charge]
    exact congrArg (_ + ·) (ih (t.step (fun m => ok.1 (List.mem_append_right _ m))) rest)

theorem price_eq (nd : ds.Nodup) (red : ∀ d ∈ ds, Reduced d) (once : xs.Nodup) :
    price (ds.map eval) xs = problem.cost ds xs := by
  have t : Tracks ds (ds.map eval) [] := by
    refine ⟨nd,red,fun g => ?_⟩
    have sl (f : Fn) (a) : slice f [] a = f := by funext y; unfold slice mix; simp
    simp [sl,eq_comm]
  exact t.sum_eq xs (by simpa)


theorem uses_iff : uses f v ↔ ∃ a b, (∀ i, i ≠ v → a i = b i) ∧ f a ≠ f b := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨_,_,fun i ne => by simp [assign,ne],h⟩
  rintro ⟨a,b,s,d⟩
  have e (z : Env) (hz : ∀ i, i ≠ v → a i = z i) : assign a v (z v) = z := by
    funext i
    by_cases h : i = v
    · simp [assign,h]
    simp [assign,h,hz _ h]
  refine ⟨a,fun h => d ?_⟩
  have eq : f (assign a v (a v)) = f (assign a v (b v)) := by
    cases a v <;> cases b v <;> simp [h]
  rwa [e a (fun _ _ => rfl),e b s] at eq

theorem mix_left (m : v ∈ xs) (a b : Env) : mix xs a b v = a v := if_pos m
theorem mix_right (m : v ∉ xs) (a b : Env) : mix xs a b v = b v := if_neg m

theorem slice_symm {xs ys : List Var} (h : ∀ v, v ∈ xs ↔ v ∈ ys) (a : Env) :
    slice f xs a = slice f ys a := by
  funext b
  apply congrArg f
  funext v
  simp [mix,h]

theorem slice_uses (u : uses (slice f xs a) v) : uses f v ∧ v ∉ xs := by
  obtain ⟨x,y,s,m⟩ := uses_iff.mp u
  refine ⟨uses_iff.mpr ⟨mix xs a x,mix xs a y,?_,m⟩,fun mem => m ?_⟩
  · intro i ne; simp [mix,s i ne]
  apply congrArg f
  funext i
  by_cases h : i = v
  · subst i; exact (mix_left mem ..).trans (mix_left mem ..).symm
  simp [mix,s i h]

theorem within.mem (h : within f xs) (u : uses f v) : v ∈ xs := by
  apply Classical.byContradiction
  intro n
  obtain ⟨x,y,s,m⟩ := uses_iff.mp u
  exact m (h (fun i mi => s i (by rintro rfl; contradiction)))

#print axioms price_eq
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector
