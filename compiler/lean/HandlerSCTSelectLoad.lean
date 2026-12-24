import HandlerSCTSelectEnable
import HandlerSCTSelectBridge

/-!
The fixed array of selector variables supplies codeword coordinates.
The chosen order determines the marker and the tag positions only.
Every gated root gets two tags. Unused tags denote the false function.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector

variable {fs gs : List Fn} {pre ys : List Var} {v : Var}

private theorem layer_incl (h : ∀ f ∈ fs, f ∈ gs ∨ f = (fun _ => false)) :
    layer fs pre v ⊆ layer gs pre v := by
  intro g m
  obtain ⟨⟨f,mf,a,rfl⟩,u⟩ := layer_mem.mp m
  rcases h _ mf with mem|rfl
  · exact layer_mem.mpr ⟨⟨_,mem,a,rfl⟩,u⟩
  obtain ⟨_,ne⟩ := u
  exact False.elim (ne rfl)

theorem price_padding (sub : fs ⊆ gs) (pad : ∀ g ∈ gs, g ∈ fs ∨ g = (fun _ => false))
    (ys : List Var) : price gs ys = price fs ys := by
  classical
  have eq (pre : List Var) (v : Var) : (layer gs pre v).length = (layer fs pre v).length :=
    Nat.le_antisymm (size_le (layer_nd ..) (layer_incl pad))
      (size_le (layer_nd ..) (layer_incl (fun _ m => Or.inl (sub m))))
  unfold price
  suffices ∀ pre, sum gs pre ys = sum fs pre ys from this []
  induction ys with
  | nil => intro; rfl
  | cons v vs ih => intro; simp only [sum,eq,ih]

namespace Bank

variable {tags : List Var} {cs : List Env} {a b : Env}

/-- Match exactly the tag coordinates. The codewords have additional
coordinates, so testing equality of entire environments would be wrong. -/
def lookupTag (tags : List Var) : List Env → List Fn → Env → Fn
  | c::cs, f::fs, a => if matchesAt tags a c then f else lookupTag tags cs fs a
  | _, _, _ => fun _ => false

theorem lookupTag_same (agree : same tags a b) (cs : List Env) (fs : List Fn) :
    lookupTag tags cs fs a = lookupTag tags cs fs b := by
  induction cs generalizing fs with
  | nil => rfl
  | cons c cs ih =>
    cases fs with
    | nil => rfl
    | cons f fs =>
      have eq : matchesAt tags a c = matchesAt tags b c := by
        rw [Bool.eq_iff_iff,match_iff,match_iff]
        exact ⟨fun h v m => (agree v m).symm.trans (h v m),
          fun h v m => (agree v m).trans (h v m)⟩
      rw [lookupTag,lookupTag,eq,ih]

theorem lookupTag_layout (sub : cs ⊆ cube tags) (nd : cs.Nodup) (fit : fs.length ≤ cs.length) :
    cs.map (lookupTag tags cs fs) = fs ++ List.replicate (cs.length - fs.length) (fun _ => false) := by
  induction cs generalizing fs with
  | nil =>
    cases fs with
    | nil => rfl
    | cons f fs => simp at fit
  | cons c cs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨mem,sub⟩ := List.cons_subset.mp sub
    cases fs with
    | nil =>
      simp only [List.map_cons,List.length_nil,Nat.sub_zero,List.nil_append,
        List.length_cons,List.replicate_succ]
      have e : cs.map (lookupTag tags (c::cs) []) = cs.map (lookupTag tags cs []) := by
        apply List.map_congr_left
        intro a _
        cases cs <;> rfl
      rw [e,ih sub nd (by simp)]
      rfl
    | cons f fs =>
      have e : cs.map (lookupTag tags (c::cs) (f::fs)) = cs.map (lookupTag tags cs fs) := by
        apply List.map_congr_left
        intro a ma
        have diff : ¬ matchesAt tags a c = true := fun h =>
          fresh ((cube_ext (sub ma) mem (match_iff.mp h)) ▸ ma)
        rw [lookupTag,if_neg diff]
      have hit : matchesAt tags c c = true := match_iff.mpr (fun _ _ => rfl)
      simp only [List.length_cons,Nat.succ_le_succ_iff] at fit
      rw [List.map_cons,e,ih sub nd fit,lookupTag,if_pos hit]
      simp

variable {ds : List BDD} {xs σ τ : List Var} {z : Var} {s : Bank}

def scale (ds : List BDD) := SelectCode.radius (count ds + ds.length)
def payload (ds : List BDD) (z : Var) := (ds.map eval).map (gate z)

private def arrange (ds : List BDD) (xs : List Var) (z : Var) (words : List Env) (σ : List Var) : Bank :=
  let δ := scale ds
  let i := σ.length - (δ+1)
  let tags := σ.drop (i+1)
  let roots := payload ds z
  { core := σ.take i
    j := σ[i]?.getD default
    tags
    data := xs ++ [z]
    words
    label := lookupTag tags (cube tags) (roots ++ roots)
    q := 2*δ+4 }

private theorem arrange_words (ds xs z ws σ) : (arrange ds xs z ws σ).words = ws := rfl

def load (ds : List BDD) (xs : List Var) (z : Var) (τ σ : List Var) : Bank :=
  arrange ds xs z (codeWords τ (scale ds)) σ

theorem scale_bound (ds : List BDD) : 2*ds.length ≤ 2^(scale ds) ∧
    8*(count ds+1) < 2^(2*scale ds+4) := by
  have h := Nat.lt_log2_self (n := count ds + ds.length + 1)
  have big : 8*(count ds + ds.length+1) < 2^(scale ds) := by
    unfold scale SelectCode.radius
    rw [Nat.pow_add] at h ⊢
    omega
  have more := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : scale ds ≤ 2*scale ds+4)
  omega

theorem load_order (len : τ.length = 8192*scale ds) (p : σ.Perm τ) :
    (load ds xs z τ σ).sel = σ ∧ (load ds xs z τ σ).tags.length = scale ds := by
  have lo : 6 ≤ scale ds := (SelectCode.radius_spec _).1
  have hi := p.length_eq
  let i := σ.length - (scale ds+1)
  have ok : i < σ.length := by unfold i; omega
  constructor
  · change σ.take i ++ (σ[i]?.getD default :: σ.drop (i+1)) = σ
    rw [List.getElem?_eq_getElem ok,Option.getD_some,← List.drop_eq_getElem_cons ok,
      List.take_append_drop]
  change (σ.drop (i+1)).length = scale ds
  rw [List.length_drop]
  unfold i
  omega


structure Loaded (s : Bank) (ds : List BDD) (xs : List Var) (z : Var) (τ σ : List Var) : Prop where
  good : s.Good
  sel : s.sel = σ
  words : s.words = codeWords τ (scale ds)
  data : s.data = xs ++ [z]
  q : s.q = 2*scale ds+4
  tags : s.tags.length = scale ds
  size : s.sel.length = 8192*scale ds
  labels : s.labels = (payload ds z ++ payload ds z) ++
    List.replicate (2^(scale ds) - 2*ds.length) (fun _ => false)
  bound : 8*(count ds+1) < 2^s.q

theorem Loaded.price (h : s.Loaded ds xs z τ σ) (ys : List Var) :
    Selector.price s.labels ys = Selector.price ((ds.map eval).map (gate z)) ys := by
  rw [h.labels]
  apply price_padding
  · intro f m
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl m)))
  intro f m
  rcases List.mem_append.mp m with m|m
  · exact .inl ((List.mem_append.mp m).elim id id)
  exact .inr (List.mem_replicate.mp m).2

theorem load_words (ds xs z τ σ) : (load ds xs z τ σ).words = codeWords τ (scale ds) :=
  arrange_words ds xs z (codeWords τ (scale ds)) σ

theorem load_spec (live : Live ds xs) (out : z ∉ xs)
    (sat : ∃ f ∈ ds.map eval, ∃ a, f a = true) (nd : τ.Nodup)
    (len : τ.length = 8192*scale ds) (dis : ∀ v ∈ τ, v ∉ xs ++ [z]) (p : σ.Perm τ) :
    (load ds xs z τ σ).Loaded ds xs z τ σ := by
  let s := load ds xs z τ σ
  obtain ⟨order,dim⟩ : s.sel = σ ∧ s.tags.length = scale ds := load_order len p
  have data : s.data = xs ++ [z] := rfl
  have ord : s.sel.Perm τ := order.symm ▸ p
  have spec : s.Coded τ (scale ds) :=
    ⟨nd,(SelectCode.radius_spec _).1,len,ord,dim,rfl,load_words ds xs z τ σ⟩
  have tests : s.tests.Nodup := by
    rw [tests,data,List.nodup_append]
    refine ⟨ord.symm.nodup nd,List.nodup_append.mpr ⟨live.once,by simp,?_⟩,?_⟩
    · intro v m w mem eq
      obtain rfl := List.mem_singleton.mp mem
      exact out (eq ▸ m)
    intro v m w mem eq
    exact dis v (ord.subset m) (eq.symm ▸ mem)
  have tag (a b : Env) (agree : same s.tags a b) : s.label a = s.label b :=
    lookupTag_same agree _ _
  have table : s.labels = (payload ds z ++ payload ds z) ++
      List.replicate (2^(scale ds) - 2*ds.length) (fun _ => false) := by
    have cap := (scale_bound ds).1
    have width : (payload ds z ++ payload ds z).length = 2*ds.length := by
      simp [payload,Nat.two_mul]
    have size : (cube s.tags).length = 2^(scale ds) := by rw [cube_length,dim]
    have e := lookupTag_layout (tags := s.tags) (cs := cube s.tags)
      (fs := payload ds z ++ payload ds z) (fun _ m => m)
      (cube_nd (List.nodup_cons.mp (List.nodup_append.mp (ord.symm.nodup nd)).2.1).2)
      (by rw [width,size]; exact cap)
    rw [width,size] at e
    exact e
  have range (a : Env) : (∃ f ∈ ds.map eval, gate z f = s.label a) ∨ s.label a = (fun _ => false) := by
    obtain ⟨b,m,agree⟩ := cube_all s.tags a
    have mem : s.label a ∈ s.labels := List.mem_map.mpr ⟨b,m,(tag _ _ agree).symm⟩
    rw [table] at mem
    rcases List.mem_append.mp mem with m|m
    · exact .inl (List.mem_map.mp ((List.mem_append.mp m).elim id id))
    exact .inr (List.mem_replicate.mp m).2
  refine ⟨spec.good tests ?_ tag ?_ ?_,order,spec.words,data,rfl,dim,ord.length_eq.trans len,table,(scale_bound ds).2⟩
  · intro a
    rcases range a with ⟨f,m,e⟩|e
    · rw [← e,data]
      exact gate_within (eval_within live m) z
    rw [e]
    intro _ _ _; rfl
  · refine ⟨fun _ => false,fun a => ?_⟩
    rcases range a with ⟨f,m,e⟩|e
    · rw [← e]
      exact gate_zero _ _
    rw [e]
  intro v mv
  obtain ⟨f,m,u⟩ := gate_essential live out sat v mv
  have mf : f ∈ s.labels := by
    rw [table]
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl m)))
  obtain ⟨a,_,e⟩ := List.mem_map.mp mf
  exact ⟨a,e.symm ▸ u⟩

/-- Each construction list is polynomial in the size of the input forest.
This bounds the selector truth table, the codewords and the label array.
The separate bound on search trials also includes unsuccessful seeds. -/
theorem Loaded.size_bounds (h : s.Loaded ds xs z τ σ) :
    2^s.sel.length ≤ (128*(count ds + ds.length + 1))^8192 ∧
    s.words.length ≤ (128*(count ds + ds.length + 1))^256 ∧
    s.labels.length ≤ 128*(count ds + ds.length + 1) ∧
    SelectCode.trials (scale ds) ≤ 2*(128*(count ds + ds.length + 1))^16384 := by
  have cap : 2^scale ds ≤ 128*(count ds + ds.length + 1) :=
    (SelectCode.radius_spec _).2.2
  have bound (k : Nat) : 2^(k * scale ds) ≤ (128*(count ds + ds.length + 1))^k := by
    rw [Nat.mul_comm,Nat.pow_mul]
    exact Nat.pow_le_pow_left cap k
  refine ⟨?_,?_,?_,SelectCode.trial_bound (count ds + ds.length)⟩
  · rw [h.size]
    exact bound 8192
  · rw [h.words,codeWords_length]
    exact bound _
  · rw [Bank.labels,List.length_map,cube_length,h.tags]
    exact cap

#print axioms load_spec
#print axioms Loaded.price
end Bank
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector
