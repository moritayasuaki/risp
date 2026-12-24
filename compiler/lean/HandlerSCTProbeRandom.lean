import HandlerSCTProbePool

/-! With a uniformly chosen seed, at most one third may be wrong on
each of the two alternative inputs for a given cell. Thus at least
one third of the seeds must read that cell on the common input. -/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Probe

variable {α : Type}

private theorem forced_count (seeds : List α) (reads : α → List Nat)
    (miss : α → Nat → Bool → Bool) (i : Nat)
    (force : ∀ a, i ∈ reads a ∨ miss a i false = true ∨ miss a i true = true) :
    seeds.length ≤ (seeds.countP fun a => (reads a).contains i) +
      (seeds.countP fun a => miss a i false) + (seeds.countP fun a => miss a i true) := by
  induction seeds with
  | nil => simp
  | cons a seeds ih =>
    simp only [List.length_cons,List.countP_cons]
    rcases force a with hr|hf|ht
    · rw [if_pos (List.contains_iff_mem.mpr hr)]
      omega
    · rw [if_pos hf]
      omega
    · rw [if_pos ht]
      omega

/-- Count one probe per distinct (seed position, relevant cell) pair. -/
private def cells (seeds : List α) (keys : List Nat) (reads : α → List Nat) :=
  (seeds.map fun a => keys.countP (fun i => (reads a).contains i)).sum

private theorem cells_cons (seeds : List α) (keys : List Nat) (reads : α → List Nat)
    (i : Nat) :
    cells seeds (i :: keys) reads = cells seeds keys reads +
      (seeds.countP fun a => (reads a).contains i) := by
  induction seeds with
  | nil => simp [cells]
  | cons a seeds ih =>
    simp only [cells,List.map_cons,List.sum_cons,List.countP_cons] at ih ⊢
    omega

theorem expected_probes (seeds : List α) (m : Nat) (reads : α → List Nat)
    (miss : α → Nat → Bool → Bool)
    (low : ∀ i < m, ∀ b, 3 * (seeds.countP fun a => miss a i b) ≤ seeds.length)
    (force : ∀ a i, i < m → i ∈ reads a ∨ miss a i false = true ∨ miss a i true = true) :
    m * seeds.length ≤ 3 * (seeds.map fun a => (reads a).length).sum := by
  have lower (keys : List Nat) (bounds : ∀ i ∈ keys, i < m) :
      keys.length * seeds.length ≤ 3 * cells seeds keys reads := by
    induction keys with
    | nil => simp
    | cons i keys ih =>
      have less := bounds i List.mem_cons_self
      have body := ih (fun j mem => bounds j (List.mem_cons_of_mem i mem))
      have seen := forced_count seeds reads miss i (fun a => force a i less)
      have wrong₀ := low i less false
      have wrong₁ := low i less true
      rw [List.length_cons,Nat.succ_mul,cells_cons]
      omega
  have upper (xs : List α) :
      cells xs (List.range m) reads ≤ (xs.map fun a => (reads a).length).sum := by
    induction xs with
    | nil => simp [cells]
    | cons a xs ih =>
      simp only [cells,List.map_cons,List.sum_cons] at ih ⊢
      apply Nat.add_le_add _ ih
      rw [List.countP_eq_length_filter]
      apply size_le (List.nodup_range.filter _)
      intro i mem
      exact List.contains_iff_mem.mp (List.mem_filter.mp mem).2
  have first := lower (List.range m) (fun _ mem => List.mem_range.mp mem)
  rw [List.length_range] at first
  exact Nat.le_trans first (Nat.mul_le_mul_left 3 (upper seeds))

#print axioms expected_probes
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Probe
