import HandlerStringWord

/-!
If p ++ u = v ++ p, the concrete strings u and v differ by a cyclic
rotation. The proof places no bound on p, which may represent many reads.
-/
namespace Risp.HandlerGroup.Strings

private theorem conjugate {p u v : List Char} (h : p ++ u = v ++ p) :
    ∃ a b, v = a ++ b ∧ u = b ++ a := by
  induction p generalizing v with
  | nil =>
    simp only [List.nil_append, List.append_nil] at h
    exact ⟨[], v, rfl, by simp [h]⟩
  | cons c p ih =>
    cases v with
    | nil =>
      have empty : u = [] := List.append_inj_right (h.trans (List.append_nil (c :: p)).symm) rfl
      exact ⟨[], [], rfl, empty⟩
    | cons d v =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      have step : p ++ u = (v ++ [c]) ++ p := by simp [h]
      obtain ⟨a,b,hv,hu⟩ := ih step
      rcases List.eq_nil_or_concat b with rfl | ⟨t,e,rfl⟩
      · simp only [List.append_nil] at hv
        exact ⟨[c],v,rfl,by simp [hu, hv]⟩
      · rw [List.concat_eq_append, ← List.append_assoc, List.append_singleton_inj] at hv
        obtain ⟨rfl,rfl⟩ := hv
        exact ⟨c::a,t,rfl,by simp [hu, List.concat_eq_append]⟩

private def rotation (u v : List Char) : Bool :=
  (List.range (v.length+1)).any fun i => v.drop i ++ v.take i == u

private theorem rotation_of_eq {p u v : List Char} (h : p ++ u = v ++ p) :
    rotation u v = true := by
  obtain ⟨a,b,rfl,rfl⟩ := conjugate h
  apply List.any_eq_true.mpr
  refine ⟨a.length, List.mem_range.mpr ?_, ?_⟩
  · rw [List.length_append]
    omega
  · simp

private def testRotation (p u v q : Word) : Bool :=
  if p == q && u.all fixedPart && v.all fixedPart && v.length ≤ 256 then
    rotation (eval [] u) (eval [] v)
  else true

private theorem testRotation_of_eq {w : World} {p u v q : Word}
    (h : eval w (p ++ u) = eval w (v ++ q)) : testRotation p u v q = true := by
  unfold testRotation
  split
  · rename_i ok
    simp only [Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨rfl,hu⟩,hv⟩,_⟩ := ok
    rw [← fixed_eval w hu, ← fixed_eval w hv]
    apply rotation_of_eq (p := eval w p)
    simpa only [eval, List.flatMap_append] using h
  · rfl

/-- Split at the first variable on the right and match the residual
block against the left prefix. Only the literal rotation search is bounded. -/
private def direction (x y : Word) : Bool :=
  let k := (y.takeWhile fixedPart).length
  let q := y.drop k
  testRotation (x.take q.length) (x.drop q.length) (y.take k) q

private theorem direction_of_eq {w : World} {x y : Word} (h : eval w x = eval w y) :
    direction x y = true := by
  unfold direction
  apply testRotation_of_eq (w := w)
  simpa only [List.take_append_drop] using h

def rotationCompatible (x y : Word) : Bool := direction x y && direction y x

theorem rotationCompatible_of_eq {w : World} {x y : Word} (h : eval w x = eval w y) :
    rotationCompatible x y = true :=
  Bool.and_eq_true_iff.mpr ⟨direction_of_eq h, direction_of_eq h.symm⟩

#print axioms rotationCompatible_of_eq
end Risp.HandlerGroup.Strings
