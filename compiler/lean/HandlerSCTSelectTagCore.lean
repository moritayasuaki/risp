import HandlerSCTSingleCompose

/-!
A word is a conjunction of signed tests in slot zero. Payloads use
positive slots. Putting these words first in storage makes concatenation
and recovery structural, independently of the candidate ordering.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.SelectTag

abbrev Word := List (Var × Bool)
def keys (t : Word) := t.map Prod.fst
def Markers (vs : List Var) := ∀ v ∈ vs, v.1 = 0
def Data (vs : List Var) := ∀ v ∈ vs, 0 < v.1
def Sorted (t : Word) := (keys t).Pairwise Before ∧ Markers (keys t)
structure Payload (d : BDD) : Prop where
  red : Reduced d
  pos : ∀ v, Depends d v → 0 < v.1

def sign (v : Var) (b : Bool) (d : BDD) :=
  if b then mk v (.leaf false) d else mk v d (.leaf false)

def mark : Word → BDD → BDD
  | [],d => d
  | (v,b)::t,d => sign v b (mark t d)

variable {t u : Word} {v w : Var} {b : Bool} {d e : BDD}

@[simp] theorem keys_cons (v : Var) (b : Bool) (t : Word) :
    keys ((v,b)::t) = v :: keys t := rfl

theorem Sorted.head (h : Sorted ((v,b)::t)) : v.1 = 0 := h.2 _ List.mem_cons_self

theorem Sorted.tail (h : Sorted ((v,b)::t)) : Sorted t :=
  ⟨(List.pairwise_cons.mp h.1).2,fun _ m => h.2 _ (List.mem_cons_of_mem _ m)⟩

theorem Sorted.fresh (h : Sorted ((v,b)::t)) : v ∉ keys t := by
  intro m
  have e := (List.pairwise_cons.mp h.1).1 _ m
  exact e.asymm e

theorem Sorted.sub (h : Sorted t) (le : u.Sublist t) : Sorted u := by
  have sub := le.map Prod.fst
  exact ⟨h.1.sublist sub,fun w m => h.2 w (sub.subset m)⟩

theorem leaf (b : Bool) : Payload (.leaf b) :=
  ⟨trivial,fun _ ⟨_,h⟩ => (h rfl).elim⟩

theorem Payload.after (p : Payload d) (z : v.1 = 0) : After v d := by
  cases d with
  | leaf => trivial
  | node w l r s =>
    have hd := p.pos w ((depends_node p.red w).mpr (.inl rfl))
    exact .inl (by omega)

theorem Payload.cut (p : Payload d) (w : Var) (x : Bool) : Payload (cofactor w x d) :=
  ⟨cofactor_reduced _ _ p.red,fun v dep => p.pos _ (depends_cofactor p.red w x v dep).2⟩

theorem Payload.fixed (p : Payload d) (h : v.1 = 0) (x : Bool) : cofactor v x d = d := by
  apply cofactor_inactive p.red
  apply Bool.eq_false_iff.mpr
  intro on
  have pos := p.pos _ ((depends_iff p.red _).mpr (of_decide_eq_true on))
  omega

theorem mark_red (h : Sorted t) (p : Payload d) : Reduced (mark t d) := by
  induction t with
  | nil => exact p.red
  | cons z t ih =>
    obtain ⟨v,b⟩ := z
    have rd := ih h.tail
    have after : After v (mark t d) := by
      cases t with
      | nil => exact p.after h.head
      | cons z t =>
        obtain ⟨w,c⟩ := z
        have lt := (List.pairwise_cons.mp h.1).1 w List.mem_cons_self
        by_cases eq : mark t d = .leaf false
        · cases c <;> simp [mark,sign,eq,mk,After]
        · cases c <;> simp [mark,sign,mk,eq,Ne.symm eq,After] <;> exact lt
    cases b
    · exact mk_reduced rd trivial after trivial
    · exact mk_reduced trivial rd trivial after

@[simp] theorem mark_zero (t : Word) : mark t (.leaf false) = .leaf false := by
  induction t with
  | nil => rfl
  | cons z t ih =>
    obtain ⟨v,b⟩ := z
    cases b <;> simp [mark,sign,ih,mk]

theorem nonzero (ne : d ≠ .leaf false) (t : Word) : mark t d ≠ .leaf false := by
  induction t with
  | nil => exact ne
  | cons z t ih =>
    obtain ⟨v,b⟩ := z
    cases b <;> simp [mark,sign,mk,ih,Ne.symm ih]

theorem mark_inj (len : t.length = u.length) (a : d ≠ .leaf false)
    (b : e ≠ .leaf false) (eq : mark t d = mark u e) : t = u ∧ d = e := by
  induction t generalizing u with
  | nil =>
    cases u with
    | nil => exact ⟨rfl,eq⟩
    | cons => contradiction
  | cons z t ih =>
    cases u with
    | nil => contradiction
    | cons y u =>
      obtain ⟨v,c⟩ := z
      obtain ⟨w,g⟩ := y
      have n := nonzero a t
      have m := nonzero b u
      have step := ih (Nat.succ.inj len)
      cases c <;> cases g <;>
        simp [mark,sign,mk,n,m,Ne.symm n,Ne.symm m] at eq ⊢ <;> grind

theorem mark_payload (t : Word) (eq : mark t d = mark t e) : d = e := by
  by_cases h : d = .leaf false
  · subst d
    exact Classical.byContradiction fun n => nonzero (Ne.symm n) t (eq.symm.trans (mark_zero _))
  by_cases g : e = .leaf false
  · subst e
    exact (nonzero h t (eq.trans (mark_zero _))).elim
  exact (mark_inj rfl h g eq).2

theorem mark_dep (h : Sorted t) (p : Payload d) (nz : d ≠ .leaf false) (w : Var) :
    Depends (mark t d) w ↔ w ∈ keys t ∨ Depends d w := by
  induction t with
  | nil => simp [mark,keys]
  | cons z t ih =>
    obtain ⟨v,b⟩ := z
    have rd := mark_red h p
    have n := nonzero nz t
    have off : ¬ Depends (.leaf false) w := fun ⟨_,ne⟩ => ne rfl
    cases b <;> simp only [mark,sign,mk,Bool.false_eq_true,if_false,if_true,
      if_neg n,if_neg (Ne.symm n)] at rd ⊢ <;>
      rw [depends_node rd,ih h.tail] <;> simp [off,or_assoc]

@[simp] theorem eval_mark_cons (v : Var) (b : Bool) (t : Word) (d : BDD) (f : Var → Bool) :
    eval (mark ((v,b)::t) d) f = if f v = b then eval (mark t d) f else false := by
  cases b <;> cases e : f v <;> simp [mark,sign,eval_mk,e,eval]

theorem mark_data (h : Sorted t) (p : Payload d) (pos : 0 < v.1) (x : Bool) :
    cofactor v x (mark t d) = mark t (cofactor v x d) := by
  apply canonical (cofactor_reduced v x (mark_red h p)) (mark_red h (p.cut v x))
  intro f
  rw [cofactor_eval _ _ (mark_red h p)]
  induction t with
  | nil => exact (cofactor_eval _ _ p.red _).symm
  | cons z t ih =>
    obtain ⟨w,b⟩ := z
    have ne : w ≠ v := by intro e; have := h.head; rw [e] at this; omega
    simp only [eval_mark_cons,assign,if_neg ne]
    exact congrArg (fun e => if f w = b then e else false) (ih h.tail)

theorem mark_active (h : Sorted t) (p : Payload d) (pos : 0 < v.1) :
    active v (mark t d) = active v d := by
  apply Bool.eq_iff_iff.mpr
  simp only [active,decide_eq_true_eq,mark_data h p pos]
  exact ⟨fun ne eq => ne (congrArg (mark t) eq), fun ne eq => ne (mark_payload t eq)⟩

def remove (v : Var) (t : Word) := t.filter fun a => a.1 != v
def fits (v : Var) (x : Bool) (t : Word) := t.all fun a => a.1 != v || a.2 == x

theorem missing (v : Var) (t : Word) : v ∉ keys (remove v t) := by
  simp [remove,keys]

theorem unaffected (h : v ∉ keys t) (x : Bool) : remove v t = t ∧ fits v x t := by
  have ne (a : Var × Bool) (m : a ∈ t) : a.1 ≠ v := fun e =>
    h (e ▸ List.mem_map_of_mem (f := Prod.fst) m)
  exact ⟨List.filter_eq_self.mpr (fun a m => bne_iff_ne.mpr (ne a m)),
    List.all_eq_true.mpr (fun a m => by simp [ne a m])⟩

theorem mark_cut (h : Sorted t) (p : Payload d) (z : v.1 = 0) (x : Bool) :
    cofactor v x (mark t d) = if fits v x t then mark (remove v t) d else .leaf false := by
  have red := cofactor_reduced v x (mark_red h p)
  have red' : Reduced (if fits v x t then mark (remove v t) d else .leaf false) := by
    split
    · exact mark_red (h.sub List.filter_sublist) p
    · trivial
  apply canonical red red'
  intro f
  rw [cofactor_eval _ _ (mark_red h p)]
  clear red red'
  have fixed : eval d (assign f v x) = eval d f := by
    rw [← cofactor_eval _ _ p.red,p.fixed z]
  induction t with
  | nil => exact fixed
  | cons z t ih =>
    obtain ⟨w,b⟩ := z
    have step := ih h.tail
    by_cases e : w = v
    · subst w
      obtain ⟨rem,same⟩ := unaffected h.fresh x
      have remove_eq : remove v ((v,b)::t) = remove v t := by simp [remove]
      have fits_eq : fits v x ((v,b)::t) = (b == x) := by
        unfold fits at *
        rw [List.all_cons,same]
        simp
      rw [remove_eq,fits_eq,eval_mark_cons,step,same,if_pos rfl]
      cases b <;> cases x <;> simp [assign,eval]
    · have remove_eq : remove v ((w,b)::t) = (w,b)::remove v t := by simp [remove,e]
      have fits_eq : fits v x ((w,b)::t) = fits v x t := by simp [fits,e]
      rw [remove_eq,fits_eq,eval_mark_cons,step]
      cases he : fits v x t <;> simp [assign,e,eval]

theorem choose (h : Sorted t) (m : v ∈ keys t) :
    ∃ x, fits v x t = true := by
  induction t with
  | nil => contradiction
  | cons z t ih =>
    obtain ⟨w,b⟩ := z
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨b,by simpa [fits] using (unaffected h.fresh b).2⟩
    · obtain ⟨x,hit⟩ := ih h.tail m
      have ne : w ≠ v := fun e => h.fresh (e.symm ▸ m)
      exact ⟨x,by simpa [fits,ne] using hit⟩

theorem restore (h : Sorted t) (g : Sorted u) (same : keys t = keys u)
    (a : fits v b t) (c : fits v b u) (eq : remove v t = remove v u) :
    t = u := by
  induction t generalizing u with
  | nil => cases u <;> simp_all [keys]
  | cons z t ih =>
    obtain ⟨w,d⟩ := z
    cases u with
    | nil => contradiction
    | cons z u =>
      obtain ⟨r,e⟩ := z
      obtain ⟨rfl,ks⟩ := List.cons.inj same
      by_cases ne : w = v
      · subst w
        have tail : t = u := by
          rw [show t = remove v t from (unaffected h.fresh b).1.symm,
            show u = remove v u from (unaffected g.fresh b).1.symm]
          simpa [remove] using eq
        simp [fits] at a c
        simp [a.1,c.1,tail]
      · simp [remove,ne] at eq
        rw [List.cons.injEq]
        refine ⟨by simp [eq.1],?_⟩
        exact ih h.tail g.tail ks (by simpa [fits,ne] using a)
          (by simpa [fits,ne] using c) eq.2

#print axioms mark_data
#print axioms mark_cut
#print axioms restore
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.SelectTag
