import MachinePrefixes

namespace Risp.Machine.Aliases

def SharedBelow (entries : List (Nat × Operand)) (bound : Nat) : Prop :=
  ∀ id a, (id,Operand.shared a) ∈ entries → a.root < bound

def rootOf : Local → Nat
  | .owner r => r
  | .handle a _ => a.root

def readOnly : Local → Bool
  | .handle _ false => true
  | _ => false

private theorem owner_lower {id r : Nat} (mem : (id,Local.owner r) ∈ (formalBlock start xs).locals) :
    start ≤ r := by
  induction xs generalizing start with
  | nil => contradiction
  | cons entry rest ih =>
    rcases entry with ⟨i,o⟩
    cases o with
    | shared a =>
      simp only [formalBlock,List.mem_cons,Prod.mk.injEq] at mem
      rcases mem with ⟨_,contra⟩ | old
      · contradiction
      · exact ih old
    | value v =>
      simp only [formalBlock,List.mem_cons,Prod.mk.injEq] at mem
      rcases mem with ⟨_,eq⟩ | old
      · cases eq; exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_succ _) (ih old)

private theorem handle_origin {id : Nat} {a : Address} {u : Bool}
    (mem : (id,Local.handle a u) ∈ (formalBlock start xs).locals) :
    u = false ∧ (id,Operand.shared a) ∈ xs := by
  induction xs generalizing start with
  | nil => contradiction
  | cons entry rest ih =>
    rcases entry with ⟨i,o⟩
    cases o with
    | shared addr =>
      rcases List.mem_cons.mp mem with eq | old
      · cases eq; exact ⟨rfl,List.mem_cons_self⟩
      · obtain ⟨b,h⟩ := ih old; exact ⟨b,List.mem_cons_of_mem _ h⟩
    | value v =>
      rcases List.mem_cons.mp mem with eq | old
      · cases eq
      · obtain ⟨b,h⟩ := ih old; exact ⟨b,List.mem_cons_of_mem _ h⟩

private theorem separate_owned (safe : SharedBelow xs start)
    (a : (i,Local.owner r) ∈ (formalBlock start xs).locals)
    (b : (j,l) ∈ (formalBlock start xs).locals) (same : rootOf l = r) : i = j := by
  cases l with
  | handle addr unique =>
    obtain ⟨_,mem⟩ := handle_origin b
    exact False.elim ((Nat.not_lt_of_ge (owner_lower a)) (same ▸ safe _ _ mem))
  | owner other =>
    change other = r at same
    subst other
    clear safe
    induction xs generalizing start with
    | nil => contradiction
    | cons item items ih =>
      rcases item with ⟨key,o⟩
      cases o with
      | shared addr =>
        simp only [formalBlock,List.mem_cons,Prod.mk.injEq,reduceCtorEq,
          and_false,false_or] at a b
        exact ih a b
      | value v =>
        simp only [formalBlock,List.mem_cons,Prod.mk.injEq,Local.owner.injEq] at a b
        rcases a with ⟨ia,eq⟩ | ma <;> rcases b with ⟨jb,eq'⟩ | mb
        · exact ia.trans jb.symm
        · have lo := owner_lower mb; omega
        · have lo := owner_lower ma; omega
        · exact ih ma mb

/-- Two different formals at the same dynamic root must both be shared.
    The claim allows distinct actual descriptors into a common host tree. -/
theorem common_root_is_shared (safe : SharedBelow xs start)
    (a : (i,l) ∈ (formalBlock start xs).locals)
    (b : (j,r) ∈ (formalBlock start xs).locals)
    (distinct : i ≠ j) (same : rootOf l = rootOf r) :
    readOnly l = true ∧ readOnly r = true := by
  cases l with
  | owner id => exact False.elim (distinct (separate_owned safe a b same.symm))
  | handle left u =>
    obtain ⟨rfl,_⟩ := handle_origin a
    cases r with
    | owner id => exact False.elim (distinct (separate_owned safe b a same).symm)
    | handle right w => obtain ⟨rfl,_⟩ := handle_origin b; exact ⟨rfl,rfl⟩

private theorem lookup_member {entries : List (Nat × α)} (found : entries.lookup n = some v) :
    (n,v) ∈ entries := by
  obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp found
  simp [eq]

theorem dispatch_bounds {keys : List Nat} {args : List Operand} (good : Prefix.WellFormed s)
    (stack : s.operands = args.reverse ++ suspended) :
    SharedBelow (keys.zip args) s.nextRoot := by
  intro key addr member
  have actual := (List.of_mem_zip member).2
  have active : addr ∈ Prefix.pins s := by
    apply List.mem_filterMap.mpr
    exact ⟨.shared addr,by simp [stack,actual],rfl⟩
  have live := good.2.2 addr active
  cases base : s.store.lookup addr.root with
  | none => simp [observed,base,bind,Option.bind] at live
  | some cell =>
    exact good.2.1.2 _ (List.mem_map_of_mem (lookup_member base))

private def fieldsOf : Local → List Bool
  | .owner _ => []
  | .handle a _ => a.fields

def actualPlace (base : Local) (fields : List Bool) : Risp.Flow.Place :=
  ⟨rootOf base,fieldsOf base ++ fields⟩

private theorem cancel_prefix {base first second : List Bool} (h : base ++ first <+: base ++ second) :
    first <+: second := by
  obtain ⟨suffix,eq⟩ := h
  exact ⟨suffix, List.append_cancel_left (by simpa only [List.append_assoc] using eq)⟩

/-- Overlap after projection either comes from overlapping static paths or
    from two compatible shared formals. Datum-child selectors can narrow these
    field footprints further without introducing an overlap. -/
theorem dispatched_overlap {keys : List Nat} {args : List Operand} {p q : Risp.Flow.Place} (good : Prefix.WellFormed s)
    (stack : s.operands = args.reverse ++ suspended)
    (left : ((formalBlock s.nextRoot (keys.zip args)).locals.reverse).lookup p.root = some a)
    (right : ((formalBlock s.nextRoot (keys.zip args)).locals.reverse).lookup q.root = some b)
    (conflict : Risp.Flow.Overlap (actualPlace a p.fields) (actualPlace b q.fields)) :
    Risp.Flow.Overlap p q ∨ (readOnly a = true ∧ readOnly b = true) := by
  by_cases same : p.root = q.root
  · have ab : a = b := by rw [same,right] at left; exact (Option.some.inj left).symm
    subst b
    left
    rcases conflict with ⟨_,h⟩ | ⟨_,h⟩
    · exact Or.inl ⟨same,cancel_prefix h⟩
    · exact Or.inr ⟨same.symm,cancel_prefix h⟩
  · right
    have rootEq : rootOf a = rootOf b := conflict.elim (fun h => h.1) (fun h => h.1.symm)
    apply common_root_is_shared (dispatch_bounds (keys := keys) good stack) _ _ same rootEq
    · simpa using lookup_member left
    · simpa using lookup_member right

#print axioms dispatch_bounds
#print axioms dispatched_overlap
#print axioms common_root_is_shared
end Risp.Machine.Aliases
