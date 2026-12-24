import HandlerSCTSelectLayer

/-! A common fresh enable bit forces all roots to zero. Putting it
last costs exactly one additional node, and any interleaving costs
at least as much as deleting the bit and adding one. -/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector

def gate (z : Var) (f : Fn) : Fn := fun a => a z && f a
private def enable (z : Var) (f : Fn) : Fn := fun a => f (assign a z true)

variable {z v : Var} {xs ys pre us : List Var} {f g : Fn} {fs : List Fn}
    {ds : List BDD} {a : Env}

theorem eval_within (h : Live ds xs) (m : f ∈ ds.map eval) : within f xs := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp m
  intro a b e
  have samePull : pull 0 xs a = pull 0 xs b := by
    funext i
    unfold pull
    cases k : xs[i.1-0]? with
    | none => rfl
    | some x => simp [e x (List.mem_of_getElem? k)]
  rw [← eval_pull 0 h.once (h.framed hd) a,samePull,eval_pull 0 h.once (h.framed hd)]

theorem gate_within (w : within f xs) (z : Var) : within (gate z f) (xs ++ [z]) := by
  intro a b e
  have eq := w (fun i m => e i (List.mem_append_left _ m))
  rw [gate,gate,eq,e z (by simp)]

theorem gate_zero (z : Var) (f : Fn) : gate z f (fun _ => false) = false := rfl

private theorem enabled_uses (u : uses (enable z f) v) : uses f v := by
  obtain ⟨x,y,agree,diff⟩ := uses_iff.mp u
  refine uses_iff.mpr ⟨assign x z true,assign y z true,?_,diff⟩
  intro i n
  simp [assign,agree i n]

private theorem gate_enabled (w : within f xs) (out : z ∉ xs) : enable z (gate z f) = f := by
  funext a
  have e : f (assign a z true) = f a := by
    apply w
    intro i m
    have ne : i ≠ z := fun k => out (k ▸ m)
    simp [assign,ne]
  simp only [enable,gate,e]
  simp [assign]

theorem gate_uses (w : within f xs) (out : z ∉ xs) (u : uses f v) : uses (gate z f) v := by
  apply enabled_uses
  rwa [gate_enabled w out]

theorem gate_marker (w : within f xs) (out : z ∉ xs) (sat : f a = true) :
    uses (gate z f) z := by
  refine ⟨a,?_⟩
  have eq := congrFun (gate_enabled w out) a
  rw [sat] at eq
  change gate z f (assign a z true) = true at eq
  rw [eq]
  simp [gate,assign]

theorem gate_essential (h : Live ds xs) (out : z ∉ xs)
    (sat : ∃ f ∈ ds.map eval, ∃ a, f a = true) (v : Var) (m : v ∈ xs ++ [z]) :
    ∃ g ∈ (ds.map eval).map (gate z), uses g v := by
  rcases List.mem_append.mp m with mem|mem
  · obtain ⟨d,hd,u⟩ := (h.support v).mp mem
    have md : eval d ∈ ds.map eval := List.mem_map_of_mem hd
    exact ⟨_,List.mem_map_of_mem md,gate_uses (eval_within h md) out u⟩
  obtain rfl := List.mem_singleton.mp mem
  obtain ⟨f,mf,a,ok⟩ := sat
  exact ⟨_,List.mem_map_of_mem mf,gate_marker (eval_within h mf) out ok⟩

private theorem enable_slice (w : within f xs) (out : z ∉ xs) (pre : List Var) (a : Env) :
    enable z (slice (gate z f) pre (assign a z true)) =
      slice f (pre.filter (· != z)) a := by
  funext b
  have on : mix pre (assign a z true) (assign b z true) z = true := by
    by_cases m : z ∈ pre <;> simp [mix,assign,m]
  simp only [enable,slice,gate,on,Bool.true_and]
  apply w
  intro i m
  have ne : i ≠ z := fun k => out (k ▸ m)
  simp [mix,assign,ne]

private theorem gate_layer_lower (w : ∀ f ∈ fs, within f xs) (out : z ∉ xs)
    (pre : List Var) :
    (layer fs (pre.filter (· != z)) v).length ≤ (layer (fs.map (gate z)) pre v).length := by
  apply cover (layer_nd ..) (fun a b => a = enable z b)
  · intro g m
    obtain ⟨⟨f,mf,a,rfl⟩,u⟩ := layer_mem.mp m
    have eq := enable_slice (w f mf) out pre a
    refine ⟨_,layer_mem.mpr ⟨⟨_,List.mem_map_of_mem mf,assign a z true,rfl⟩,
      enabled_uses (z := z) ?_⟩,eq.symm⟩
    rwa [eq]
  intro _ _ _ _ _ e e'
  exact e.trans e'.symm

private theorem gate_layer_pos (w : ∀ f ∈ fs, within f xs) (out : z ∉ xs)
    (sat : ∃ f ∈ fs, ∃ a, f a = true) (fresh : z ∉ pre) :
    1 ≤ (layer (fs.map (gate z)) pre z).length := by
  obtain ⟨f,m,a,ok⟩ := sat
  apply List.length_pos_of_mem (a := slice (gate z f) pre a)
  refine layer_mem.mpr ⟨⟨_,List.mem_map_of_mem m,a,rfl⟩,a,?_⟩
  have eq : f (mix pre a (assign a z true)) = f a := by
    apply w _ m
    intro i mi
    have ne : i ≠ z := fun k => out (k ▸ mi)
    simp [mix,assign,ne]
  simp only [slice,gate,eq,ok,mix_right fresh]
  simp [assign]


private theorem gate_sum_lower (w : ∀ f ∈ fs, within f xs) (out : z ∉ xs)
    (sat : ∃ f ∈ fs, ∃ a, f a = true) (once : ys.Nodup) (fresh : z ∈ ys → z ∉ pre) :
    (if z ∈ ys then 1 else 0) + sum fs (pre.filter (· != z)) (ys.filter (· != z))
      ≤ sum (fs.map (gate z)) pre ys := by
  induction ys generalizing pre with
  | nil => simp [sum]
  | cons v vs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp once
    by_cases e : v = z
    · subst v
      have step := ih (pre := z::pre) nd (fun m => False.elim (no m))
      have pos := gate_layer_pos w out sat (fresh List.mem_cons_self)
      simp only [sum,List.mem_cons,true_or,if_true,List.filter_cons,bne_self_eq_false,
        Bool.false_eq_true,if_false,if_neg no,Nat.zero_add] at step ⊢
      exact Nat.add_le_add pos step
    have fresh' : z ∈ vs → z ∉ v::pre := fun m t =>
      (List.mem_cons.mp t).elim (Ne.symm e) (fresh (List.mem_cons_of_mem _ m))
    have step := ih nd fresh'
    have head := gate_layer_lower (v := v) w out pre
    simp only [List.mem_cons,Ne.symm e,false_or,List.filter_cons,bne_iff_ne.mpr e,
      if_true,sum] at step ⊢
    omega

theorem gate_price_lower (h : Live ds xs) (out : z ∉ xs)
    (sat : ∃ f ∈ ds.map eval, ∃ a, f a = true) (p : ys.Perm (xs ++ [z])) :
    1 + price (ds.map eval) (ys.filter (· != z)) ≤ price ((ds.map eval).map (gate z)) ys := by
  have nd := p.symm.nodup (List.nodup_append.mpr ⟨h.once,by simp,by
    intro i m j t eq
    obtain rfl := List.mem_singleton.mp t
    exact out (eq ▸ m)⟩)
  have hz := p.mem_iff.mpr (show z ∈ xs ++ [z] by simp)
  simpa [hz,price] using gate_sum_lower (fun _ m => eval_within h m) out sat nd
    (pre := []) (by simp)

theorem gate_perm (out : z ∉ xs) (p : ys.Perm (xs ++ [z])) :
    (ys.filter (· != z)).Perm xs := by
  have e : xs.filter (· != z) = xs := List.filter_eq_self.mpr (fun i m =>
    bne_iff_ne.mpr (fun k => out (k ▸ m)))
  simpa [e] using p.filter (· != z)

private theorem gate_layer_upper (fresh : z ∉ pre) (ne : v ≠ z) (fs : List Fn) :
    (layer (fs.map (gate z)) pre v).length ≤ (layer fs pre v).length := by
  apply cover (layer_nd ..) (fun g f => g = gate z f)
  · intro g m
    obtain ⟨⟨h,mh,a,rfl⟩,u⟩ := layer_mem.mp m
    obtain ⟨f,mf,rfl⟩ := List.mem_map.mp mh
    have eq : slice (gate z f) pre a = gate z (slice f pre a) := by
      funext b
      simp only [gate,slice,mix_right fresh]
    refine ⟨slice f pre a,layer_mem.mpr ⟨⟨_,mf,a,rfl⟩,?_⟩,eq⟩
    rw [eq] at u
    obtain ⟨b,diff⟩ := u
    refine ⟨b,fun e => diff ?_⟩
    simp only [gate,e]
    simp [assign,Ne.symm ne]
  intro _ _ _ _ _ e e'
  exact e.trans e'.symm

private theorem gate_layer_last (w : ∀ f ∈ fs, within f xs) (all : xs ⊆ pre)
    (fresh : z ∉ pre) : (layer (fs.map (gate z)) pre z).length ≤ 1 := by
  have eq (g : Fn) (m : g ∈ layer (fs.map (gate z)) pre z) : g = (fun a => a z) := by
    obtain ⟨⟨h,mh,a,rfl⟩,u⟩ := layer_mem.mp m
    obtain ⟨f,mf,rfl⟩ := List.mem_map.mp mh
    have fixed (b) : slice (gate z f) pre a b = (b z && f a) := by
      have e : f (mix pre a b) = f a := w _ mf (fun _ m => mix_left (all m) ..)
      simp only [slice,gate,mix_right fresh,e]
    obtain ⟨b,diff⟩ := u
    cases ok : f a with
    | false => simp [fixed,ok] at diff
    | true => funext c; simp [fixed,ok]
  exact fit (r := [true]) (layer_nd ..) (fun _ => true) (fun _ _ => List.mem_cons_self)
    (fun _ m _ n _ => (eq _ m).trans (eq _ n).symm)

private theorem gate_sum_upper (w : ∀ f ∈ fs, within f xs) (all : xs ⊆ us ++ pre)
    (fresh : z ∉ us ++ pre) :
    sum (fs.map (gate z)) pre (us ++ [z]) ≤ 1 + sum fs pre us := by
  induction us generalizing pre with
  | nil =>
    simp only [List.nil_append] at all fresh
    simpa [sum] using gate_layer_last w all fresh
  | cons v vs ih =>
    have next : xs ⊆ vs ++ (v :: pre) := by
      intro i m
      have h := all m
      simp only [List.mem_append,List.mem_cons] at h ⊢
      exact h.elim (fun t => t.elim (fun e => .inr (.inl e)) Or.inl) (fun e => .inr (.inr e))
    simp only [List.mem_append,List.mem_cons,not_or] at fresh
    have step := ih next (by simp [fresh.1.1,fresh.1.2,fresh.2])
    have head := gate_layer_upper fresh.2 (Ne.symm fresh.1.1) fs
    simp only [List.cons_append,sum]
    omega

theorem gate_price_upper (h : Live ds xs) (out : z ∉ xs) (p : us.Perm xs) :
    price ((ds.map eval).map (gate z)) (us ++ [z]) ≤ 1 + price (ds.map eval) us :=
  gate_sum_upper (fun _ m => eval_within h m) (by simpa using p.symm.subset)
    (by simpa [p.mem_iff] using out)

#print axioms gate_price_lower
#print axioms gate_price_upper
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector
