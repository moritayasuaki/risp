import HandlerSCTCapped

/-!
Last-test recurrence for prefix orders, with all prices saturated at the
cost of the original forest. An unrecorded prefix inherits the best
order of the shorter key. Memo entries contain no residual BDD.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Sparse

abbrev Table := Std.HashMap (List Var) (List Var)

/-- Read a key backwards. Stop at the longest saved prefix, then
append the remaining variables in input order. Never enumerate subkeys. -/
def inheritOrder (t : Table) : List Var → List Var
  | [] => []
  | v :: vs =>
    match t[(v :: vs).reverse]? with
    | some order => order
    | none => inheritOrder t vs ++ [v]

def lookup (t : Table) (xs : List Var) := inheritOrder t xs.reverse

def price (ds : List BDD) (xs : List Var) := capped ds xs (count ds)

def Best (ds : List BDD) (xs order : List Var) : Prop :=
  order.Perm xs ∧ ∀ ys, ys.Perm xs → price ds order ≤ price ds ys

def candidate (t : Table) (xs : List Var) (v : Var) := lookup t (xs.erase v) ++ [v]

def pick (ds : List BDD) (t : Table) (xs : List Var) : List Var → List Var
  | [] => xs
  | v :: vs =>
    let prior := pick ds t xs vs
    let next := candidate t xs v
    if price ds next < price ds prior then next else prior

variable {ds : List BDD} {vars xs ys zs : List Var} {t : Table}

theorem extend (h : Live ds vars) (sub : xs.Sublist vars)
    (best : Best ds xs ys) (p : zs.Perm xs) (v : Var) :
    price ds (ys ++ [v]) ≤ price ds (zs ++ [v]) := by
  obtain ⟨tail,full⟩ := sub.exists_perm_append
  have ok := h.perm full.symm
  have le := best.2 zs p
  simp only [price,capped_eq,Space.cost_append,
    Space.suffix_cost ok best.1 [v],Space.suffix_cost ok p [v]] at le ⊢
  omega

private theorem pick_spec (ds : List BDD) (t : Table) (xs vs : List Var)
    (perm : ∀ v ∈ vs, (candidate t xs v).Perm xs) :
    let b := pick ds t xs vs
    b.Perm xs ∧ price ds b ≤ price ds xs ∧
      ∀ v ∈ vs, price ds b ≤ price ds (candidate t xs v) := by
  induction vs with
  | nil => exact ⟨.rfl,Nat.le_refl _,by simp⟩
  | cons v vs ih =>
    obtain ⟨p,le,all⟩ := ih (fun w hw => perm w (List.mem_cons_of_mem _ hw))
    rw [pick]
    split
    · rename_i lt
      refine ⟨perm v List.mem_cons_self,Nat.le_trans (Nat.le_of_lt lt) le,?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl|mem
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_of_lt lt) (all w mem)
    · rename_i ge
      refine ⟨p,le,?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl|mem
      · exact Nat.le_of_not_gt ge
      · exact all w mem

theorem recurrence (h : Live ds vars) (sub : xs.Sublist vars)
    (prior : ∀ v ∈ xs, Best ds (xs.erase v) (lookup t (xs.erase v))) :
    Best ds xs (pick ds t xs xs) := by
  obtain ⟨p,le,all⟩ := pick_spec ds t xs xs fun v mem =>
    ((prior v mem).1.append_right [v]).trans
      (List.perm_append_comm.trans (List.perm_cons_erase mem).symm)
  refine ⟨p,?_⟩
  intro ys perm
  cases eq : ys.reverse with
  | nil =>
    have : ys = [] := by simpa using congrArg List.reverse eq
    subst ys
    have : xs = [] := List.perm_nil.mp perm.symm
    subst xs
    exact le
  | cons v vs =>
    have eq' : ys = vs.reverse ++ [v] := by simpa using congrArg List.reverse eq
    subst ys
    have front : (v :: vs.reverse).Perm xs :=
      (List.perm_append_comm (l₁ := [v]) (l₂ := vs.reverse)).trans perm
    have mem := front.subset List.mem_cons_self
    have rest := (front.trans (List.perm_cons_erase mem)).cons_inv
    exact Nat.le_trans (all v mem)
      (extend h (List.erase_sublist.trans sub) (prior v mem) rest v)

theorem Best.of_tie (best : Best ds xs ys) (perm : zs.Perm xs)
    (no : ¬price ds ys < price ds zs) : Best ds xs zs :=
  ⟨perm,fun us p => Nat.le_trans (Nat.le_of_not_gt no) (best.2 us p)⟩

#print axioms recurrence
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Sparse
