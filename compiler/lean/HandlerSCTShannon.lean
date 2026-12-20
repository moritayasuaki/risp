import HandlerSCTResidual

/-!
The Shannon expansion in search order uses the dense variable numbers
i, i+1, ... . Its distinct nonterminal count is exactly the cost charged
by the search, including when roots or descendants share subdiagrams.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact

/-- Specification for the proof. Runtime reordering builds shared layers. -/
def build (i : Nat) : List Var → BDD → BDD
  | [], d => .leaf (eval d (fun _ => false))
  | v :: xs, d => mk (i,none) (build (i+1) xs (cofactor v false d))
    (build (i+1) xs (cofactor v true d))

def rank (i : Nat) (xs : List Var) (x : Var) : Var := (i + xs.idxOf x,none)

def pull (i : Nat) (xs : List Var) (f : Var → Bool) (x : Var) :=
  (xs[x.1-i]?).map f |>.getD false

def Framed (d : BDD) (xs : List Var) := Reduced d ∧ ∀ x, Depends d x → x ∈ xs

private theorem build_after (i : Nat) (xs : List Var) (d : BDD) :
    After (i,none) (build (i+1) xs d) := by
  induction xs generalizing i d with
  | nil => trivial
  | cons v xs ih =>
    rw [build]
    exact after_mk (.inl (Nat.lt_succ_self _)) (ih (i+1) _) (ih (i+1) _)

theorem build_reduced (i : Nat) (xs : List Var) (d : BDD) : Reduced (build i xs d) := by
  induction xs generalizing i d with
  | nil => trivial
  | cons v xs ih =>
    rw [build]
    exact mk_reduced (ih _ _) (ih _ _) (build_after _ _ _) (build_after _ _ _)

variable {d e : BDD} {v : Var} {xs : List Var} {ds : List BDD}

private theorem Framed.step (h : Framed d (v :: xs)) (b : Bool) :
    Framed (cofactor v b d) xs := by
  refine ⟨cofactor_reduced _ _ h.1,?_⟩
  intro x dep
  have ⟨ne,dep'⟩ := depends_cofactor h.1 v b x dep
  exact (List.mem_cons.mp (h.2 _ dep')).resolve_left ne

private theorem eval_rank (i : Nat) (nd : xs.Nodup) (h : Framed d xs)
    (f g : Var → Bool) (agree : ∀ x ∈ xs, f (rank i xs x) = g x) :
    eval (build i xs d) f = eval d g := by
  induction xs generalizing i d with
  | nil =>
    cases d with
    | leaf => rfl
    | node w => exact False.elim (List.not_mem_nil
        (h.2 w ((depends_node h.1 w).mpr (.inl rfl))))
  | cons v xs ih =>
    have head : f (i,none) = g v := by simpa [rank] using agree v (by simp)
    have tail : ∀ x ∈ xs, f (rank (i+1) xs x) = g x := by
      intro x hx
      have ne : v ≠ x := by rintro rfl; exact (List.nodup_cons.mp nd).1 hx
      have eq : rank (i+1) xs x = rank i (v::xs) x := by
        simp [rank,List.idxOf_cons,beq_eq_false_iff_ne.mpr ne,Nat.add_assoc,Nat.add_comm 1]
      rw [eq]
      exact agree x (.tail _ hx)
    have bit (b : Bool) : eval (build (i+1) xs (cofactor v b d)) f = eval d (assign g v b) :=
      (ih (i+1) (List.nodup_cons.mp nd).2 (h.step b) tail).trans (cofactor_eval _ _ h.1 g)
    have idg : assign g v (g v) = g := by
      funext x
      by_cases eq : x = v <;> simp [assign,eq]
    rw [build,eval_mk,head,bit,bit]
    cases eq : g v <;> rw [eq] at idg <;> simp [idg]

theorem eval_build (i : Nat) (nd : xs.Nodup) (h : Framed d xs) (f : Var → Bool) :
    eval (build i xs d) f = eval d (fun v => f (rank i xs v)) :=
  eval_rank i nd h _ _ (fun _ _ => rfl)

private theorem lookup {x : Var} (hx : x ∈ xs) : xs[xs.idxOf x]? = some x := by
  induction xs with
  | nil => contradiction
  | cons v xs ih =>
    by_cases eq : v = x
    · simp [eq]
    · simp [List.idxOf_cons,beq_eq_false_iff_ne.mpr eq,ih ((List.mem_cons.mp hx).resolve_left (Ne.symm eq))]

theorem eval_pull (i : Nat) (nd : xs.Nodup) (h : Framed d xs) (f : Var → Bool) :
    eval (build i xs d) (pull i xs f) = eval d f := by
  apply eval_rank i nd h
  intro x hx
  simp [pull,rank,lookup hx]

private theorem build_inj (i : Nat) (nd : xs.Nodup) (hd : Framed d xs) (he : Framed e xs)
    (eq : build i xs d = build i xs e) : d = e := by
  apply canonical hd.1 he.1
  intro f
  rw [← eval_pull i nd hd,← eval_pull i nd he,eq]

theorem Live.framed (h : Live ds xs) (hd : d ∈ ds) : Framed d xs :=
  ⟨h.red d hd,fun x dep => (h.support x).mpr ⟨d,hd,dep⟩⟩

private theorem distinct (h : Live ds xs) (i : Nat) : (ds.map (build i xs)).Nodup :=
  List.pairwise_map.mpr (h.nd.imp_of_mem fun ha hb ne eq =>
    ne (build_inj i h.once (h.framed ha) (h.framed hb) eq))

private theorem skip_level (h : After v d) :
    hasRoot v d = false ∧ children v d = [d] := by
  cases d with
  | leaf => exact ⟨rfl,rfl⟩
  | node w =>
    have ne : v ≠ w := by
      rintro rfl
      exact Before.asymm h h
    simp [hasRoot,children,ne]

/-- A decision survives reduction precisely when the two residuals
are distinct. Rebuilding over the suffix is injective on those residuals. -/
private theorem level (i : Nat) (nd : xs.Nodup) (h : Framed d (v::xs)) :
    let out := build i (v::xs) d
    (After (i,none) out ∨ hasRoot (i,none) out = true) ∧
    hasRoot (i,none) out = active v d ∧
    children (i,none) out = (fork v d).map (build (i+1) xs) := by
  dsimp only
  rw [build]
  cases on : active v d
  · rw [cofactor_inactive h.1 on false,cofactor_inactive h.1 on true,mk,if_pos rfl]
    have later := build_after i xs d
    exact ⟨.inl later,(skip_level later).1,by simpa [fork,on] using (skip_level later).2⟩
  · have ne : cofactor v false d ≠ cofactor v true d := of_decide_eq_true on
    have diff : build (i+1) xs (cofactor v false d) ≠ build (i+1) xs (cofactor v true d) :=
      fun eq => ne (build_inj _ nd (h.step _) (h.step _) eq)
    simp [mk,diff,hasRoot,children,fork,on]

private theorem forest_step (i : Nat) (h : Live ds (v::xs)) :
    count (ds.map (build i (v::xs))) = (ds.filter (active v)).length +
      count ((advance ds v).map (build (i+1) xs)) := by
  have step := fun d (hd : d ∈ ds) =>
    level i (List.nodup_cons.mp h.once).2 (h.framed hd)
  rw [count_step (i,none) _ (distinct h i) (by
    intro x hx
    obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hx
    exact ⟨build_reduced _ _ _,(step d hd).1⟩)]
  rw [List.filter_map,List.length_map]
  congr 1
  · exact congrArg List.length (List.filter_congr fun d hd => (step d hd).2.1)
  · apply count_congr
    intro z
    rw [List.flatMap_map,advance]
    simp only [List.mem_map,List.mem_eraseDups]
    rw [← List.mem_map,List.map_flatMap,List.mem_flatMap,List.mem_flatMap]
    exact exists_congr fun d => and_congr_right fun hd =>
      by rw [(step d hd).2.2]

/-- The cost function counts actual distinct shared decisions, with no
charge for duplicate residuals or terminal nodes. -/
theorem cost_eq (h : Live ds xs) (i : Nat) :
    problem.cost ds xs = count (ds.map (build i xs)) := by
  induction xs generalizing ds i with
  | nil =>
    rw [Problem.cost]
    symm
    apply count_leaves
    intro x hx
    obtain ⟨d,_,rfl⟩ := List.mem_map.mp hx
    exact ⟨_,rfl⟩
  | cons v xs ih =>
    rw [forest_step i h,← ih h.step,Problem.cost,problem_step]
#print axioms eval_pull
#print axioms eval_build
#print axioms cost_eq
end Risp.HandlerGroup.SizeChange.ROBDD.Exact
