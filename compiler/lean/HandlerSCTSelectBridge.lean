import HandlerSCTSelectCode
import HandlerSCTSelectFunction

/-!
Fix the encoding order τ when constructing the selector code. The guard can
subsequently be optimized in any permutation, with its tail chosen afterwards.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector

open SelectCode

def bindBits : List Var → Bits → Env
  | v::vs, b::bs => assign (bindBits vs bs) v b
  | _, _ => fun _ => false

def codeWords (τ : List Var) (δ : Nat) : List Env :=
    (entries (256*δ)).map fun u => bindBits τ (code δ u)

theorem codeWords_length (τ : List Var) (δ : Nat) :
    (codeWords τ δ).length = 2^(256*δ) := by rw [codeWords,List.length_map,entries_length]

variable {τ xs : List Var} {x : Bits} {a b : Env} {δ : Nat}

theorem bindBits_inv (nd : τ.Nodup) (len : x.length = τ.length) :
    τ.map (bindBits τ x) = x := by
  induction τ generalizing x with
  | nil => simp at len; simp [len]
  | cons v vs ih =>
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp nd
    cases x with
    | nil => simp at len
    | cons b bs =>
      have eq : vs.map (assign (bindBits vs bs) v b) = vs.map (bindBits vs bs) := by
        apply List.map_congr_left
        intro w m
        have ne : w ≠ v := fun e => fresh (e ▸ m)
        simp [assign,ne]
      simp only [List.length_cons,Nat.succ.injEq] at len
      rw [bindBits,List.map_cons,eq,ih nd len]
      simp [assign]

def maskFor (τ xs : List Var) : Bits := τ.map xs.contains

private theorem zip_mask (a : Env) : project (maskFor τ xs) (τ.map a) =
    τ.map (fun v => xs.contains v && a v) := by
  induction τ with
  | nil => rfl
  | cons v vs ih => simp [project,maskFor] at ih ⊢

theorem bits_iff (sub : xs ⊆ τ) :
    project (maskFor τ xs) (τ.map a) = project (maskFor τ xs) (τ.map b) ↔ same xs a b := by
  rw [zip_mask,zip_mask,List.map_inj_left]
  constructor
  · intro h v m
    simpa [m] using h v (sub m)
  intro h v _
  by_cases m : v ∈ xs
  · simp [m,h v m]
  simp [m]

private theorem count_mask : weight (maskFor τ xs) = (τ.filter xs.contains).length := by
  induction τ with
  | nil => rfl
  | cons v vs ih =>
    by_cases m : v ∈ xs <;> simp [weight,maskFor,m] at ih ⊢ <;> omega

theorem mask_le (nd : τ.Nodup) : weight (maskFor τ xs) ≤ xs.length := by
  rw [count_mask]
  exact size_le (nd.filter _) (fun _ m => List.contains_iff_mem.mp (List.mem_filter.mp m).2)

theorem mask_ge (sub : xs ⊆ τ) (nd : xs.Nodup) : xs.length ≤ weight (maskFor τ xs) := by
  rw [count_mask]
  exact size_le nd (fun _ m => List.mem_filter.mpr ⟨sub m,List.contains_iff_mem.mpr m⟩)


theorem codeWords_fill (pos : 1 ≤ δ) (len : τ.length = 8192*δ) (nd : τ.Nodup)
    (sub : xs ⊆ τ) (small : xs.length ≤ 4*δ) (a : Env) :
    ∃ c ∈ codeWords τ δ, same xs a c := by
  have size : (maskFor τ xs).length = 8192*δ := by rw [maskFor,List.length_map,len]
  have width : (τ.map a).length = 8192*δ := by rw [List.length_map,len]
  obtain ⟨u,lu,eq⟩ := project_onto pos size (Nat.le_trans (mask_le nd) small) width
  refine ⟨bindBits τ (code δ u),List.mem_map_of_mem (entries_mem.mpr lu),(bits_iff sub).mp ?_⟩
  rw [bindBits_inv nd ((code_length lu).trans len.symm)]
  exact eq

theorem codeWords_unique (pos : 1 ≤ δ) (len : τ.length = 8192*δ) (nd : τ.Nodup)
    (sub : xs ⊆ τ) (nxs : xs.Nodup) (many : τ.length - xs.length ≤ 8192*δ/3)
    (ca : a ∈ codeWords τ δ) (cb : b ∈ codeWords τ δ) (eq : same xs a b) : a = b := by
  have size : (maskFor τ xs).length = 8192*δ := by rw [maskFor,List.length_map,len]
  obtain ⟨u,lu,rfl⟩ := List.mem_map.mp ca
  obtain ⟨v,lv,rfl⟩ := List.mem_map.mp cb
  have hu := entries_mem.mp lu
  have hv := entries_mem.mp lv
  have agree := (bits_iff sub).mpr eq
  rw [bindBits_inv nd ((code_length hu).trans len.symm),
      bindBits_inv nd ((code_length hv).trans len.symm)] at agree
  have := mask_ge sub nxs
  rw [project_inj pos size (by omega) hu hv agree]

theorem codeWords_few (pos : 1 ≤ δ) (len : τ.length = 8192*δ) (nd : τ.Nodup)
    (sub : xs ⊆ τ) (nxs : xs.Nodup) (many : 12*(τ.length - xs.length) ≤ 7*(8192*δ))
    (a : Env) : ((codeWords τ δ).filter (Bank.matchesAt xs a)).length < 8 := by
  have size : (maskFor τ xs).length = 8192*δ := by rw [maskFor,List.length_map,len]
  have := mask_ge sub nxs
  have bound := fiber_small pos size (by omega) (τ.map a)
  rw [codeWords,List.filter_map,List.length_map]
  refine Nat.lt_of_le_of_lt (Nat.le_of_eq (congrArg List.length (List.filter_congr ?_))) bound
  intro u hu
  have lu := entries_mem.mp hu
  rw [Bool.eq_iff_iff,Function.comp_apply,Bank.match_iff,← bits_iff sub,
    bindBits_inv nd ((code_length lu).trans len.symm),decide_eq_true_eq]
  exact eq_comm

namespace Bank

/-- All order-independent requirements of the selector coding argument. -/
structure Coded (s : Bank) (τ : List Var) (δ : Nat) : Prop where
  nd : τ.Nodup
  large : 6 ≤ δ
  len : τ.length = 8192*δ
  ord : s.sel.Perm τ
  dim : s.tags.length = δ
  cut : s.q = 2*δ+4
  words : s.words = codeWords τ δ

variable {s : Bank}

theorem Coded.core_length (h : s.Coded τ δ) : s.core.length + (δ+1) = 8192*δ := by
  have e := h.ord.length_eq
  rw [sel,tail,List.length_append,List.length_cons,h.dim,h.len] at e
  exact e

theorem Coded.pos (h : s.Coded τ δ) : 1 ≤ δ := Nat.le_trans (by decide : 1 ≤ 6) h.large

theorem Coded.core_nd (h : s.Coded τ δ) : s.core.Nodup :=
  (List.nodup_append.mp (h.ord.symm.nodup h.nd)).1

theorem Coded.fill (h : s.Coded τ δ) (xs : List Var) (sub : xs ⊆ s.core)
    (small : xs.length ≤ s.q) (a : Env) : ∃ c ∈ s.words, same (xs ++ s.tail) a c := by
  rw [h.words]
  apply codeWords_fill h.pos h.len h.nd
  · intro v m
    apply h.ord.subset
    exact List.mem_append.mpr ((List.mem_append.mp m).imp_left (fun e => sub e))
  rw [List.length_append,tail,List.length_cons,h.dim]
  have := h.large
  rw [h.cut] at small
  omega

theorem Coded.unique (h : s.Coded τ δ) (xs : List Var) (_sub : xs ⊆ s.core)
    (small : xs.length ≤ s.q) (c : Env) (hc : c ∈ s.words) (d : Env) (hd : d ∈ s.words)
    (eq : ∀ v ∈ s.core, v ∉ xs → c v = d v) : c = d := by
  rw [h.words] at hc hd
  apply codeWords_unique (xs := s.left xs) h.pos h.len h.nd _ (h.core_nd.filter _) _ hc hd
  · intro v m
    exact eq v (in_left.mp m).1 (in_left.mp m).2
  · intro v m
    exact h.ord.subset (core_mem (in_left.mp m).1)
  · have lo := h.core_length
    have hi : (s.past xs).length ≤ xs.length :=
      size_le (h.core_nd.filter _) (fun _ m => (in_past.mp m).2)
    have split : (s.past xs).length + (s.left xs).length = s.core.length :=
      (List.length_append.symm.trans (List.filter_append_perm xs.contains s.core).length_eq)
    have := h.large
    rw [h.len]
    rw [h.cut] at small
    omega

theorem Coded.few (h : s.Coded τ δ) (xs : List Var) (sub : xs ⊆ s.core) (nd : xs.Nodup)
    (many : s.core.length ≤ 2*xs.length) (a : Env) :
    (s.words.filter (matchesAt xs a)).length ≤ 8 := by
  rw [h.words]
  apply Nat.le_of_lt
  apply codeWords_few h.pos h.len h.nd (fun _ m => h.ord.subset (core_mem (sub m))) nd
  have lo := h.core_length
  have := h.large
  rw [h.len]
  omega

theorem Coded.good (h : s.Coded τ δ) (nd : s.tests.Nodup)
    (loc : ∀ c, within (s.label c) s.data)
    (tag : ∀ a b, same s.tags a b → s.label a = s.label b)
    (zero : ∃ a, ∀ c, s.label c a = false)
    (essential : ∀ v ∈ s.data, ∃ t, uses (s.label t) v) : s.Good := by
  refine ⟨nd,?_,loc,tag,zero,essential,h.fill,h.unique,h.few⟩
  have lo := h.core_length
  have := h.large
  rw [h.cut]
  omega

#print axioms Coded.good
end Bank
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector
