import HandlerSCTSelectTagPay

/-! Enumerate the full binary words and the shorter signed words
needed for closure. Each tag position is absent, positive or negative
in the latter enumeration. -/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.SelectTag

def pin (i : Nat) : Var := (0,some (i,false))

def pins (i : Nat) : Nat → List Var
  | 0 => []
  | n+1 => pin i :: pins (i+1) n

@[simp] theorem pins_length (i n : Nat) : (pins i n).length = n := by
  induction n generalizing i <;> simp_all [pins]

theorem pins_mem {i n v} (m : v ∈ pins i n) : ∃ j ≥ i, v = pin j := by
  induction n generalizing i with
  | zero => contradiction
  | succ n ih =>
    rcases List.mem_cons.mp m with eq|m
    · exact ⟨_,Nat.le_refl _,eq⟩
    obtain ⟨j,h,rfl⟩ := ih m
    exact ⟨j,by omega,rfl⟩

theorem pins_order (i n : Nat) : (pins i n).Pairwise Before := by
  induction n generalizing i with
  | zero => exact .nil
  | succ n ih =>
    refine List.pairwise_cons.mpr ⟨?_,ih _⟩
    intro v m
    obtain ⟨j,h,rfl⟩ := pins_mem m
    exact .inr ⟨rfl,show 2*i+1 < 2*j+1 by omega⟩

def twice (v : Var) (ws : List Word) :=
  ws.map ((v,false) :: ·) ++ ws.map ((v,true) :: ·)

def words : List Var → List Word
  | [] => [[]]
  | v::vs => twice v (words vs)

def partials : List Var → List Word
  | [] => [[]]
  | v::vs =>
    let ws := partials vs
    ws ++ twice v ws

theorem words_length (ts : List Var) : (words ts).length = 2^ts.length := by
  induction ts with
  | nil => rfl
  | cons v vs ih => simp [words,twice,ih,Nat.pow_succ,Nat.mul_two]

theorem partials_length (ts : List Var) : (partials ts).length = 3^ts.length := by
  induction ts with
  | nil => rfl
  | cons v vs ih => simp [partials,twice,ih,Nat.pow_succ]; omega

theorem words_nd (ts : List Var) : (words ts).Nodup := by
  induction ts with
  | nil => simp [words]
  | cons v vs ih =>
    rw [words,twice,List.nodup_append]
    refine ⟨List.pairwise_map.mpr (ih.imp fun ne h => ne (List.cons.inj h).2),
      List.pairwise_map.mpr (ih.imp fun ne h => ne (List.cons.inj h).2),?_⟩
    rintro a h b g eq
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp g
    simp at eq

variable {t : Word} {ts : List Var} {v : Var} {d : BDD}

theorem word_keys (m : t ∈ words ts) : keys t = ts := by
  induction ts generalizing t with
  | nil => obtain rfl := List.mem_singleton.mp m; rfl
  | cons v vs ih =>
    rw [words,twice] at m
    rcases List.mem_append.mp m with a|a <;>
      obtain ⟨w,hw,rfl⟩ := List.mem_map.mp a <;> rw [keys_cons,ih hw]

theorem partial_iff : t ∈ partials ts ↔ (keys t).Sublist ts := by
  induction ts generalizing t with
  | nil => cases t <;> simp [keys,partials]
  | cons v vs ih =>
    rw [partials,List.sublist_cons_iff,List.mem_append,ih]
    apply or_congr_right
    constructor
    · rintro h
      rcases List.mem_append.mp h with a|a <;>
        obtain ⟨w,hw,rfl⟩ := List.mem_map.mp a <;> exact ⟨_,rfl,ih.mp hw⟩
    · rintro ⟨tail,h,m⟩
      cases t with
      | nil => contradiction
      | cons q t =>
        obtain ⟨u,b⟩ := q
        obtain ⟨rfl,rfl⟩ := List.cons.inj h
        cases b
        · exact List.mem_append_left _ (List.mem_map_of_mem (ih.mpr m))
        · exact List.mem_append_right _ (List.mem_map_of_mem (ih.mpr m))

def only (ts : List Var) : List BDD :=
  (((partials ts).map (fun w => mark w (.leaf true))).filter
    fun d => (Matching.label d).isSome).eraseDups

theorem only_iff : d ∈ only ts ↔ (Matching.label d).isSome ∧
    ∃ t, (keys t).Sublist ts ∧ d = mark t (.leaf true) := by
  rw [only,List.mem_eraseDups,List.mem_filter,List.mem_map,and_comm]
  exact and_congr_right fun _ => ⟨fun ⟨w,m,e⟩ => ⟨w,partial_iff.mp m,e.symm⟩,
    fun ⟨w,m,e⟩ => ⟨w,partial_iff.mpr m,e.symm⟩⟩

theorem only_bound (ts : List Var) : (only ts).length ≤ 3^ts.length := by
  unfold only
  rw [← partials_length]
  have drop (ys : List BDD) : ys.eraseDups.length ≤ ys.length :=
    size_le (unique_list _) (fun _ m => List.mem_eraseDups.mp m)
  apply Nat.le_trans (drop _)
  apply Nat.le_trans (List.length_filter_le ..)
  simp

theorem only_dep (st : ts.Pairwise Before) (tag : Markers ts)
    (a : (keys t).Sublist ts) (v) :
    Depends (mark t (.leaf true)) v ↔ v ∈ keys t := by
  have h : Sorted t := ⟨st.sublist a,fun _ m => tag _ (a.subset m)⟩
  rw [mark_dep h (leaf _) (by simp)]
  exact or_iff_left (no_leaf _ _)

def bank (ts : List Var) (st : ts.Pairwise Before) (tag : Markers ts) (ne : ts ≠ []) :
    Bank ts where
  pure := only ts
  nd := unique_list _
  red := by
    intro d hd
    obtain ⟨_,t,sub,rfl⟩ := only_iff.mp hd
    exact mark_red ⟨st.sublist sub,fun _ m => tag _ (sub.subset m)⟩ (leaf _)
  node := fun _ h => (only_iff.mp h).1
  small := by
    intro d hd v h
    obtain ⟨_,t,sub,rfl⟩ := only_iff.mp hd
    exact sub.subset ((only_dep st tag sub v).mp h)
  all := by
    intro t eq
    have sub : (keys t).Sublist ts := eq ▸ List.Sublist.refl _
    obtain ⟨v,m⟩ := List.exists_mem_of_ne_nil ts ne
    exact only_iff.mpr ⟨dep_node ((only_dep st tag sub v).mpr (eq.symm ▸ m)),_,sub,rfl⟩
  closed := by
    intro d hd v b node
    obtain ⟨_,t,sub,rfl⟩ := only_iff.mp hd
    have h : Sorted t := ⟨st.sublist sub,fun _ m => tag _ (sub.subset m)⟩
    by_cases z : v.1 = 0
    · rw [mark_cut h (leaf _) z] at node ⊢
      split at node
      · rename_i fits
        rw [if_pos fits]
        exact only_iff.mpr ⟨node,_,(List.filter_sublist.map Prod.fst).trans sub,rfl⟩
      · contradiction
    · have off : ¬ Depends (mark t (.leaf true)) v :=
        fun dep => z (h.2 v ((only_dep st tag sub v).mp dep))
      rw [inactive (mark_red h (leaf _)) off b]
      exact hd
  order := st
  slots := tag
  some := ne

def markers (n : Nat) : Bank (pins 0 (n+1)) :=
  bank _ (pins_order _ _) (fun _ m => by obtain ⟨_,_,rfl⟩ := pins_mem m; rfl)
    (by simp [pins])

#print axioms bank
#print axioms only_bound
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.SelectTag
