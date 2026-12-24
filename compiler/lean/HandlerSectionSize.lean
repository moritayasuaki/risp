import HandlerSections
import HandlerPairCompress

namespace Risp.HandlerGroup.Recompress

def adj : Seq → List (Nat × Nat)
  | .lit a :: .lit b :: xs => (a,b) :: adj (.lit b :: xs)
  | _ :: xs => adj xs
  | [] => []

def Clean (s : System) := ∀ e ∈ (sides s).flatMap adj, e.1 ≠ e.2

private theorem adj_length (u : Seq) :
    u.length ≤ (adj u).length + 2 * countVar u + 1 := by
  cases u with
  | nil => simp
  | cons a xs =>
    have ih := adj_length xs
    cases a with
    | var => simp only [List.length_cons,adj,countVar]; omega
    | lit =>
      cases xs with
      | nil => simp
      | cons b ys =>
        cases b with
        | var =>
          have := adj_length ys
          simp only [List.length_cons, adj, countVar]
          omega
        | lit =>
          rw [adj,countVar,List.length_cons, List.length_cons (a := (_, _))]
          omega

theorem adj_total (s : System) :
    mass s ≤ ((sides s).flatMap adj).length + 2 * variables s + 2 * s.length := by
  rw [← sides_length]
  unfold mass variables
  generalize sides s = xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have := adj_length x
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.length_append,List.length_cons]
    omega

namespace Plan
variable {α : Type} (p : Plan α) (out : List α → List Nat)

@[simp] theorem count_prefix (xs : List Nat) (u : Seq) :
    countVar (xs.map .lit ++ u) = countVar u := by
  induction xs <;> simp_all [countVar]

private theorem vars_word (u : Seq) (buf : List α) :
    countVar ((p.cut buf u).flatMap (emit out)) ≤ countVar u := by
  induction u generalizing buf with
  | nil => simpa [cut,emit,countVar] using Nat.le_of_eq (count_prefix (out buf) [])
  | cons x xs ih =>
    cases x with
    | lit => exact ih _
    | var i =>
      rw [cut, countVar]
      split
      · simp only [List.flatMap_cons,emit,count_prefix,List.singleton_append,countVar]
        exact Nat.add_le_add_right (ih _) _
      · exact Nat.le.step (ih _)

theorem vars_le (s : System) : variables (change (p.transform out) s) ≤ variables s := by
  simp only [variables,sides_change,List.map_map]
  exact sum_le _ _ _ fun u _ => vars_word p out u []
/-- A popped variable contributes at most two extra symbols per occurrence. -/
private theorem cut_cost (price : Piece α → Nat)
    (left : ∀ l, price (.inl l) ≤ l.length) (right : ∀ i, price (.inr i) ≤ 1)
    (u : Seq) (buf : List α) :
    ((p.cut buf u).map price).sum ≤ buf.length + u.length + 2 * countVar u := by
  induction u generalizing buf with
  | nil => simpa [cut,countVar] using left buf
  | cons a xs ih =>
    cases a with
    | lit x =>
      have h := ih (buf ++ [p.letter x])
      simp only [cut,List.length_append,List.length_cons,List.length_nil,countVar] at *
      omega
    | var i =>
      rw [cut,countVar,List.length_cons]
      have sz := p.size i
      split
      · have hd := left (buf ++ p.lo i)
        rw [List.length_append] at hd
        have hx := ih (p.hi i)
        have hv := right i
        simp only [List.map_cons,List.sum_cons]
        omega
      · have hx := ih (buf ++ p.lo i ++ p.hi i)
        simp only [List.length_append] at hx
        omega

private theorem cost_total (price : Piece α → Nat)
    (left : ∀ l, price (.inl l) ≤ l.length) (right : ∀ i, price (.inr i) ≤ 1)
    (s : System) : (((sides s).flatMap (p.cut [])).map price).sum ≤ mass s + 2 * variables s := by
  unfold mass variables
  generalize sides s = xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := p.cut_cost price left right x []
    simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
      List.length_nil] at *
    omega

theorem buf_le (s : System) : ((p.buffers s).map List.length).sum ≤ mass s + 2 * variables s := by
  let price : Piece α → Nat := Sum.elim List.length (fun _ => 0)
  refine Nat.le_trans ?_ (p.cost_total price (fun l => Nat.le_refl _) (fun _ => Nat.zero_le _) s)
  unfold buffers
  generalize (sides s).flatMap (p.cut []) = xs
  induction xs with
  | nil => simp
  | cons x xs ih =>
    cases x <;> simpa [price,Sum.getLeft?] using ih

theorem mass_le (s : System) (short : ∀ xs, (out xs).length ≤ xs.length) :
    mass (change (p.transform out) s) ≤ mass s + 2 * variables s := by
  have h := p.cost_total (fun x => (emit out x).length)
    (by intro x; simpa [emit] using short x) (fun i => Nat.le_refl _) s
  unfold mass at *
  rw [sides_change]
  generalize sides s = xs at *
  suffices ((xs.map (p.transform out)).map List.length).sum =
      ((xs.flatMap (p.cut [])).map (fun x => (emit out x).length)).sum from this ▸ h
  clear h
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,List.flatMap_cons,List.map_append,List.sum_append,ih]
    rw [transform,List.length_flatMap]

private theorem adj_emit (xs : List Nat) : adj (xs.map .lit) = edges xs := by
  fun_induction edges xs <;> simp_all [adj]
  rename_i t ht
  match t with
  | [] => rfl
  | [_] => rfl
  | a::b::xs => exact False.elim (ht a b xs rfl)

private theorem adj_gap (xs : List Nat) (i : Nat) (u : Seq) :
    adj (xs.map .lit ++ (.var i :: u)) = edges xs ++ adj u := by
  fun_induction edges xs <;> simp_all [adj]
  rename_i t ht
  match t with
  | [] => rfl
  | [_] => rfl
  | a::b::xs => exact False.elim (ht a b xs rfl)

theorem clean (s : System) (ok : ∀ xs, ∀ e ∈ edges (out xs), e.1 ≠ e.2) :
    Clean (change (p.transform out) s) := by
  intro e mem
  rw [sides_change] at mem
  obtain ⟨u,hu,h⟩ := List.mem_flatMap.mp mem
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hu
  clear hu hx
  suffices ∀ buf, e ∈ adj ((p.cut buf x).flatMap (emit out)) → e.1 ≠ e.2 from this [] h
  clear h
  induction x with
  | nil =>
    intro buf he
    simp only [cut,List.flatMap_cons,List.flatMap_nil,List.append_nil,emit,adj_emit] at he
    exact ok _ _ he
  | cons a xs ih =>
    intro buf he
    cases a with
    | lit => rw [cut] at he; exact ih _ he
    | var i =>
      rw [cut] at he
      split at he
      · simp only [List.flatMap_cons,emit,List.singleton_append,adj_gap] at he
        exact (List.mem_append.mp he).elim (ok _ _) (ih _)
      · exact ih _ he

end Plan
end Risp.HandlerGroup.Recompress
