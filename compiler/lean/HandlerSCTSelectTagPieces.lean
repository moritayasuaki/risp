import HandlerSCTSelectTagBank

/-!
Reserve a set of words for the single-variable guards. If a tag bit
is tried before a data test, projecting the guards of that data test
forces at least one new decision per two reserved words.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.SelectTag
open Barrier (atom atom_dep)
open Matching

variable {ts xs ys us vs : List Var} {t : Word} {v w : Var} {d : BDD}
  {ds es : List BDD} {ws : List Word} {gs : List Group} {B : Bank ts}

structure Reserve (ts : List Var) (ws : List Word) : Prop where
  nd : ws.Nodup
  full : ∀ t ∈ ws, keys t = ts

theorem Reserve.sorted (a : Reserve ts ws) (B : Bank ts) (m : t ∈ ws) :
    Sorted t := by rw [Sorted,a.full t m]; exact ⟨B.order,B.slots⟩

def guards (ws : List Word) (xs : List Var) : List Group :=
  ws.map (fun t => (t,xs.map atom))

theorem atm (pos : 0 < w.1) : Payload (atom w) := by
  refine ⟨Barrier.chain_reduced _ (by simp),?_⟩
  intro v dep
  rw [(atom_dep w v).mp dep]
  exact pos

theorem atom_ne (w : Var) : atom w ≠ .leaf false := by simp [atom,Barrier.chain_true]

theorem atom_inj {u w} (eq : atom u = atom w) : u = w := by
  simp [atom,Barrier.chain_true] at eq
  exact eq.1

theorem guards_clean (a : Reserve ts ws) (nd : xs.Nodup) (data : Data xs) :
    Clean ts (guards ws xs) := by
  refine ⟨by simpa [guards,Function.comp_def] using a.nd,?_⟩
  intro g m
  obtain ⟨t,h,rfl⟩ := List.mem_map.mp m
  refine ⟨a.full t h,List.pairwise_map.mpr (nd.imp fun ne eq => ne (atom_inj eq)),?_⟩
  intro d hd
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hd
  exact atm (data v hv)

theorem mem_guards : d ∈ blocks (guards ws xs) ↔ ∃ t ∈ ws, ∃ w ∈ xs, d = mark t (atom w) := by
  simp only [mem_blocks,guards,List.mem_map]
  constructor
  · rintro ⟨_,⟨t,m,rfl⟩,_,h,rfl⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
    exact ⟨t,m,w,hw,rfl⟩
  · rintro ⟨t,m,w,h,rfl⟩
    exact ⟨_,⟨t,m,rfl⟩,_,List.mem_map_of_mem h,rfl⟩

theorem guard_length (ws : List Word) (xs : List Var) :
    (blocks (guards ws xs)).length = ws.length * xs.length := by
  induction ws with
  | nil => simp [blocks,guards]
  | cons _ _ ih =>
    simp only [guards,blocks,List.map_cons,List.flatMap_cons,List.length_append,
      List.length_map,List.length_cons,Nat.succ_mul] at ih ⊢
    omega

theorem guard_nd (a : Reserve ts ws) (nd : xs.Nodup) : (blocks (guards ws xs)).Nodup := by
  induction ws with
  | nil => simp [blocks,guards]
  | cons t ws ih =>
    obtain ⟨off,tail⟩ := List.nodup_cons.mp a.nd
    have rest : Reserve ts ws :=
      ⟨tail,fun u m => a.full _ (List.mem_cons_of_mem _ m)⟩
    change (((xs.map atom).map (mark t)) ++ blocks (guards ws xs)).Nodup
    refine List.nodup_append.mpr ⟨?_,ih rest,?_⟩
    · rw [List.map_map]
      apply List.pairwise_map.mpr
      exact nd.imp fun ne eq => ne (atom_inj (mark_payload t eq))
    rintro d m _ h rfl
    obtain ⟨_,p,rfl⟩ := List.mem_map.mp m
    obtain ⟨w,_,rfl⟩ := List.mem_map.mp p
    obtain ⟨u,hu,v,_,eq⟩ := mem_guards.mp h
    have len : t.length = u.length := by
      simpa [keys] using congrArg List.length ((a.full _ List.mem_cons_self).trans (rest.full _ hu).symm)
    exact off ((mark_inj len (atom_ne _) (atom_ne _) eq).1.symm ▸ hu)

theorem atom_on (s : Sorted t) (pos : 0 < w.1) :
    Depends (mark t (atom w)) w :=
  (mark_dep s (atm pos) (atom_ne _) _).mpr (.inr ((atom_dep ..).mpr rfl))

theorem pack_nd (a : Reserve ts ws) (B : Bank ts) (nd : xs.Nodup) (data : Data xs) :
    (B.pure ++ blocks (guards ws xs)).Nodup := by
  refine List.nodup_append.mpr ⟨B.nd,guard_nd a nd,?_⟩
  rintro d m _ h rfl
  obtain ⟨t,ht,w,hw,rfl⟩ := mem_guards.mp h
  exact B.no m (data _ hw) (atom_on (a.sorted B ht) (data _ hw))

private theorem first_paid (h : Live ds (us ++ v::vs)) (m : d ∈ ds)
    (skip : ∀ u ∈ us, ¬ Depends d u) (b : Bool)
    (node : (label (cofactor v b d)).isSome) :
    cofactor v b d ∈ paid ds (us ++ v::vs) := by
  induction us generalizing ds with
  | nil =>
    have seen := (mem_advance (v := v) h.red).mpr ⟨_,m,b,rfl⟩
    exact List.mem_append_right _ (paid_root h.step seen node).1
  | cons u us ih =>
    have step := (mem_advance (v := u) h.red).mpr
      ⟨_,m,false,(inactive (h.red _ m) (skip u List.mem_cons_self) _).symm⟩
    exact List.mem_append_right _ (ih h.step step (fun x k => skip x (List.mem_cons_of_mem _ k)))

theorem forced (a : Reserve ts ws) (B : Bank ts)
    (h : Live ds (us ++ v::vs)) (pre : Data us) (z : v ∈ ts)
    (m : mark t (atom w) ∈ ds) (mem : t ∈ ws) (pos : 0 < w.1) (late : w ∈ vs) :
    mark (remove v t) (atom w) ∈ paid ds (us ++ v::vs) := by
  have k := a.sorted B mem
  obtain ⟨b,eq⟩ := choose k (show v ∈ keys t by rw [a.full _ mem]; exact z)
  have cut := mark_cut k (atm pos) (B.slots v z) b
  rw [if_pos eq] at cut
  rw [← cut]
  refine first_paid h m ?_ b (by rw [cut]; exact dep_node (atom_on (k.sub List.filter_sublist) pos))
  intro u hu dep
  rcases (mark_dep k (atm pos) (atom_ne _) u).mp dep with ht|hw
  · exact Nat.ne_of_gt (pre u hu) (k.2 u ht)
  · have eq := (atom_dep _ _).mp hw
    have both := (List.nodup_append.mp h.once).2.2
    exact both u hu w (List.mem_cons_of_mem _ late) eq

theorem distinct_extra (a : Reserve ts ws) (B : Bank ts)
    (z : v ∈ ts) (mem : t ∈ ws) (pos : 0 < w.1) (data : Data xs) :
    mark (remove v t) (atom w) ∉ B.pure ++ blocks (guards ws xs) := by
  intro m
  have s := (a.sorted B mem).sub (show (remove v t).Sublist t from List.filter_sublist)
  rcases List.mem_append.mp m with pure|block
  · exact B.no pure pos (atom_on s pos)
  obtain ⟨u,hu,r,hr,eq⟩ := mem_guards.mp block
  have p := atm (data _ hr)
  have dep := (mark_dep (a.sorted B hu) p (atom_ne _) v).mpr
    (.inl (by rw [a.full _ hu]; exact z))
  rw [← eq] at dep
  rcases (mark_dep s (atm pos) (atom_ne _) _).mp dep with m|m
  · exact missing _ _ m
  · exact Nat.ne_of_gt ((atm pos).pos _ m) (B.slots v z)


private theorem remove_keys (v : Var) (t : Word) :
    keys (remove v t) = (keys t).filter fun x => x != v := by
  rw [keys,keys,List.filter_map]
  rfl

def projectGuard (v w : Var) (t : Word) := (fits v true t,mark (remove v t) (atom w))

theorem projected_nd (a : Reserve ts ws) (B : Bank ts) (z : v ∈ ts) (w : Var) :
    (ws.map (projectGuard v w)).Nodup := by
  have fit (t : Word) (m : t ∈ ws) : fits v (fits v true t) t = true := by
    obtain ⟨b,h⟩ := choose (a.sorted B m) (show v ∈ keys t by rw [a.full _ m]; exact z)
    cases b
    · cases e : fits v true t
      · exact h
      · exact e
    · rw [h]; exact h
  apply List.pairwise_map.mpr
  refine a.nd.imp_of_mem ?_
  intro t u m n ne eq
  obtain ⟨e,h⟩ := Prod.mk.inj eq
  have same := (a.full _ m).trans (a.full _ n).symm
  have k := fit t m
  rw [e] at k
  have len : (remove v t).length = (remove v u).length := by
    have l : keys (remove v t) = keys (remove v u) := by rw [remove_keys,remove_keys,same]
    simpa [keys] using congrArg List.length l
  exact ne (restore (a.sorted B m) (a.sorted B n) same k (fit u n)
    (mark_inj len (atom_ne _) (atom_ne _) h).1)

theorem guard_lower (a : Reserve ts ws) (B : Bank ts) (nd : xs.Nodup) (data : Data xs)
    (h : Live ds (us ++ v::vs)) (pre : Data us) (z : v ∈ ts)
    (sub : B.pure ++ blocks (guards ws xs) ⊆ ds) (mw : w∈xs) (late : w∈vs) :
    2*(B.pure.length + ws.length*xs.length)+ws.length ≤ 2 * problem.cost ds (us++v::vs) := by
  let base := B.pure ++ blocks (guards ws xs)
  let costs := paid ds (us ++ v::vs)
  let rest := costs.filter fun d => !base.contains d
  have inc : base ⊆ costs.filter base.contains := by
    intro d m
    refine List.mem_filter.mpr ⟨(paid_root h (sub m) ?_).1,List.contains_iff_mem.mpr m⟩
    rcases List.mem_append.mp m with pure|block
    · exact B.node _ pure
    obtain ⟨t,ht,u,hu,rfl⟩ := mem_guards.mp block
    exact dep_node (atom_on (a.sorted B ht) (data _ hu))
  have le := size_le (pack_nd a B nd data) (fun _ m => inc m)
  have extra : ws.map (projectGuard v w) ⊆ rest.map (true,·) ++ rest.map (false,·) := by
    intro p mp
    obtain ⟨t,m,rfl⟩ := List.mem_map.mp mp
    have tagged : mark t (atom w) ∈ ds :=
      sub (List.mem_append_right _ (mem_guards.mpr ⟨t,m,w,mw,rfl⟩))
    have mem : mark (remove v t) (atom w) ∈ rest :=
      List.mem_filter.mpr ⟨forced a B h pre z tagged m (data _ mw) late,
        by simpa [base] using distinct_extra a B z m (data _ mw) data⟩
    unfold projectGuard
    cases fits v true t
    · exact List.mem_append_right _ (List.mem_map_of_mem mem)
    · exact List.mem_append_left _ (List.mem_map_of_mem mem)
  have ex := size_le (projected_nd a B z w) (fun _ m => extra m)
  have sum := (List.filter_append_perm base.contains costs).length_eq
  rw [List.length_append,guard_length] at le
  rw [List.length_append,List.length_map,List.length_map,List.length_map] at ex
  rw [List.length_append] at sum
  rw [← paid_length]
  change _ ≤ 2 * costs.length
  unfold rest at ex
  omega

end Risp.HandlerGroup.SizeChange.ROBDD.Exact.SelectTag
