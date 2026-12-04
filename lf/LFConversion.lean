import LFSoundness

/-! Parallel β reduction and the diamond property, including dependent-product
congruence. The complete development argument gives uniqueness of β-normal
forms for arbitrary LF syntax without assuming normalization as an axiom. -/
namespace Risp.LF.Conversion
open Risp.LF Risp.LF.Semantics

inductive Parallel : Term → Term → Prop where
  | refl : Parallel t t
  | pi : Parallel a a' → Parallel b b' → Parallel (.pi a b) (.pi a' b')
  | lam : Parallel b b' → Parallel (.lam b) (.lam b')
  | app : Parallel f f' → Parallel x x' → Parallel (.app f x) (.app f' x')
  | beta : Parallel b b' → Parallel x x' → Parallel (.app (.lam b) x) (subst (single x') b')

theorem rename_open (ρ : Ren) (x b : Term) :
    rename ρ (subst (single x) b) = subst (single (rename ρ x)) (rename (liftRen ρ) b) := by
  rw [rename_subst, subst_rename]
  congr 1; funext i; cases i <;> rfl

theorem rename_parallel (red : Parallel t u) (ρ : Ren) : Parallel (rename ρ t) (rename ρ u) := by
  induction red generalizing ρ with
  | refl => exact .refl
  | pi _ _ ih jh => exact .pi (ih _) (jh _)
  | lam _ ih => exact .lam (ih _)
  | app _ _ ih jh => exact .app (ih _) (jh _)
  | beta _ _ ih jh =>
    rw [rename_open]
    exact .beta (ih _) (jh _)

private theorem lifted (h : ∀ i, Parallel (σ i) (τ i)) (i : Nat) :
    Parallel (liftSub σ i) (liftSub τ i) := by
  cases i with
  | zero => exact .refl
  | succ i => exact rename_parallel (h i) Nat.succ

theorem subst_parallel (red : Parallel t u) (env : ∀ i, Parallel (σ i) (τ i)) :
    Parallel (subst σ t) (subst τ u) := by
  induction red generalizing σ τ with
  | @refl t =>
    induction t generalizing σ τ with
    | var i => exact env i
    | pi a b ih jh => exact .pi (ih env) (jh (lifted env))
    | lam b ih => exact .lam (ih (lifted env))
    | app f x ih jh => exact .app (ih env) (jh env)
    | _ => exact .refl
  | pi _ _ ih jh => exact .pi (ih env) (jh (lifted env))
  | lam _ ih => exact .lam (ih (lifted env))
  | app _ _ ih jh => exact .app (ih env) (jh env)
  | beta _ _ ih jh =>
    rw [instantiate_after,←instantiate_under]
    exact .beta (ih (lifted env)) (jh env)

def develop : Term → Term
  | .app (.lam b) x => subst (single (develop x)) (develop b)
  | .app f x => .app (develop f) (develop x)
  | .lam b => .lam (develop b)
  | .pi a b => .pi (develop a) (develop b)
  | t => t

private theorem advances (t : Term) : Parallel t (develop t) := by
  induction t using develop.induct with
  | case1 b x ih jh => exact .beta jh ih
  | case2 f x h ih jh => simp [develop]; exact .app ih jh
  | case3 b ih => exact .lam ih
  | case4 a b ih jh => exact .pi ih jh
  | case5 t h1 h2 h3 => cases t <;> simp_all [develop,Parallel.refl]

theorem complete_development (red : Parallel t u) : Parallel u (develop t) := by
  induction red with
  | refl => exact advances _
  | pi _ _ ih jh => exact .pi ih jh
  | lam _ ih => exact .lam ih
  | @app f f' x x' df dx ih jh =>
    cases f <;> try (apply Parallel.app ih jh)
    case lam b =>
      cases df with
      | refl => exact .beta (advances b) jh
      | lam db =>
        cases ih with
        | refl => exact .beta .refl jh
        | lam step => exact .beta step jh
  | beta db dx ih jh =>
    apply subst_parallel ih
    intro i
    cases i with
    | zero => exact jh
    | succ => exact .refl

theorem diamond (left : Parallel t a) (right : Parallel t b) :
    ∃ u, Parallel a u ∧ Parallel b u := ⟨develop t, complete_development left, complete_development right⟩

inductive Many : Term → Term → Prop where
  | refl : Many t t
  | step : Parallel t u → Many u v → Many t v

theorem Many.trans (h : Many a b) (j : Many b c) : Many a c := by
  induction h with
  | refl => exact j
  | step e _ ih => exact .step e (ih j)

theorem strip (h : Many t a) (j : Parallel t b) : ∃ u, Parallel a u ∧ Many b u := by
  induction h generalizing b with
  | refl => exact ⟨_, j,.refl⟩
  | step edge tail ih =>
    obtain ⟨z,p,q⟩ := diamond edge j
    obtain ⟨w,r,s⟩ := ih p
    exact ⟨w,r,.step q s⟩

theorem confluence (left : Many t a) (right : Many t b) : ∃ u, Many a u ∧ Many b u := by
  induction right generalizing a with
  | refl => exact ⟨_,.refl,left⟩
  | step edge tail ih =>
    obtain ⟨z,p,q⟩ := strip left edge
    obtain ⟨w,r,s⟩ := ih q
    exact ⟨w,.step p r,s⟩

theorem Many.map {F : Term → Term} (f : ∀ {x y}, Parallel x y → Parallel (F x) (F y))
    (h : Many a b) : Many (F a) (F b) := by
  induction h with
  | refl => exact .refl
  | step edge tail ih => exact .step (f edge) ih

theorem church_rosser (conversion : Conv a b) : ∃ c, Many a c ∧ Many b c := by
  induction conversion with
  | refl => exact ⟨_,.refl,.refl⟩
  | sym _ ih => obtain ⟨u,p,q⟩ := ih; exact ⟨u,q,p⟩
  | trans _ _ ih jh =>
    obtain ⟨u,p,q⟩ := ih; obtain ⟨v,r,s⟩ := jh
    obtain ⟨w,pu,pv⟩ := confluence q r
    exact ⟨w,p.trans pu,s.trans pv⟩
  | lam _ ih =>
    obtain ⟨u,p,q⟩ := ih; exact ⟨.lam u,p.map (fun h => .lam h),q.map (fun h => .lam h)⟩
  | app _ _ ih jh =>
    obtain ⟨u,p,q⟩ := ih; obtain ⟨v,r,s⟩ := jh
    exact ⟨.app u v, (p.map fun h => Parallel.app h .refl).trans (r.map fun h => .app .refl h),
                      (q.map fun h => Parallel.app h .refl).trans (s.map fun h => .app .refl h)⟩
  | pi _ _ ih jh =>
    obtain ⟨u,p,q⟩ := ih; obtain ⟨v,r,s⟩ := jh
    exact ⟨.pi u v, (p.map fun h => Parallel.pi h .refl).trans (r.map fun h => .pi .refl h),
                     (q.map fun h => Parallel.pi h .refl).trans (s.map fun h => .pi .refl h)⟩
  | beta => exact ⟨_, .step (.beta .refl .refl) .refl,.refl⟩

private theorem normal_fixed (nf : Normal t) (step : Parallel t u) : t = u := by
  induction nf generalizing u with
  | pi _ _ l r =>
    cases step with
    | refl => rfl
    | pi p q => rw [l p,r q]
  | lam _ ih =>
    cases step with
    | refl => rfl
    | lam p => rw [ih p]
  | app _ notLam _ l r =>
    cases step with
    | refl => rfl
    | app p q => rw [l p,r q]
    | beta => exact False.elim (notLam _ rfl)
  | _ => cases step; rfl

theorem normal_many (nf : Normal t) (path : Many t u) : t = u := by
  induction path with
  | refl => rfl
  | step e _ ih =>
    have eq := normal_fixed nf e
    exact eq.trans (ih (eq ▸ nf))

theorem normal_unique (aN : Normal a) (bN : Normal b) (c : Conv a b) : a = b := by
  obtain ⟨u,x,y⟩ := church_rosser c
  exact (normal_many aN x).trans (normal_many bN y).symm

theorem conversion_exact {k a b} {l : {u : Term // Conv a u ∧ Normal u}} {r : {u : Term // Conv b u ∧ Normal u}}
    (left : normalize k a = some l) (right : normalize k b = some r) :
    convert k a b = some true ↔ Conv a b := by
  constructor
  · exact conversion_sound
  · intro c
    have eq := normal_unique l.property.2 r.property.2 (.trans (.sym l.property.1) (.trans c r.property.1))
    simp [convert,left,right,eq]

theorem parallel_conversion (h : Parallel a b) : Conv a b := by
  induction h with
  | refl => exact .refl _
  | pi _ _ l r => exact .pi l r
  | lam _ h => exact .lam h
  | app _ _ l r => exact .app l r
  | beta _ _ l r => exact .trans (.app (.lam l) r) .beta

/-- Iterate complete developments without inspecting a typing derivation. -/
def iterate : Nat → Term → Term
  | 0, t => t
  | k+1, t => develop (iterate k t)

theorem iterate_conversion (t : Term) (k : Nat) : Conv t (iterate k t) := by
  induction k with
  | zero => exact .refl _
  | succ k ih => exact .trans ih (parallel_conversion (advances _))

private theorem catches (path : Many t n) (start : Many t (iterate k original)) :
    ∃ j, Many n (iterate j original) := by
  induction path generalizing k with
  | refl => exact ⟨_,start⟩
  | step step _ ih =>
    apply ih (k := k+1)
    exact .step (complete_development step)
      (start.map fun h => complete_development (complete_development h))

theorem iterate_reaches (conv : Conv t n) (nf : Normal n) : ∃ k, iterate k t = n := by
  obtain ⟨u,l,r⟩ := church_rosser conv
  obtain rfl := normal_many nf r
  obtain ⟨k,remaining⟩ := catches l (k := 0) (original := t) .refl
  exact ⟨k,(normal_many nf remaining).symm⟩

def isNormal : Term → Bool
  | .pi a b => isNormal a && isNormal b
  | .lam b => isNormal b
  | .app f x => isNormal f && (asLambda f).isNone && isNormal x
  | _ => true

theorem isNormal_correct (t : Term) : isNormal t = true ↔ Normal t := by
  induction t with
  | pi a b ih jh =>
    simp only [isNormal,Bool.and_eq_true,ih,jh]
    exact ⟨fun ⟨p,q⟩ => .pi p q,fun h => by cases h; exact ⟨‹_›,‹_›⟩⟩
  | lam b ih => exact ⟨fun h => .lam (ih.mp h), fun h => by cases h; exact ih.mpr ‹_›⟩
  | app f x ih jh =>
    have head : (asLambda f).isNone = true ↔ ∀ b, f ≠ .lam b := by cases f <;> simp [asLambda]
    simp only [isNormal,Bool.and_eq_true,ih,jh,head]
    exact ⟨fun ⟨⟨p,q⟩,r⟩ => .app p q r,fun h => by cases h; exact ⟨⟨‹_›,‹_›⟩,‹_›⟩⟩
  | _ => exact ⟨fun _ => by constructor,fun _ => rfl⟩

/-- Stop immediately at a normal form. Each remaining budget unit contracts
one complete parallel development throughout the term, including under binders. -/
def parallelNormalize : Normalizer
  | 0, t => if h : isNormal t then some ⟨t,.refl _,(isNormal_correct t).mp h⟩ else none
  | k+1, t =>
    if h : isNormal t then some ⟨t,.refl _,(isNormal_correct t).mp h⟩
    else do
      let r ← parallelNormalize k (develop t)
      pure ⟨r.val,.trans (parallel_conversion (advances t)) r.property.1,r.property.2⟩

theorem iterate_after (k : Nat) (t : Term) : iterate k (develop t) = iterate (k+1) t := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg develop ih

theorem sufficient_budget (nf : Normal (iterate k t)) : ∀ extra,
    (parallelNormalize (k+extra) t).isSome := by
  induction k generalizing t with
  | zero =>
    intro extra
    have ok := (isNormal_correct t).mpr nf
    cases extra <;> simp [parallelNormalize,ok]
  | succ k ih =>
    intro extra
    rw [Nat.succ_add]
    by_cases n : isNormal t
    · simp [parallelNormalize,n]
    · have next := ih (t := develop t) (by rwa [iterate_after]) extra
      cases e : parallelNormalize (k+extra) (develop t) with
      | none => simp [e] at next
      | some w => simp [parallelNormalize,n,e]

theorem comparison_exact {k a b} (left : (parallelNormalize k a).isSome)
    (right : (parallelNormalize k b).isSome) :
    (conversionFrom parallelNormalize k a b).isSome ↔ Conv a b := by
  cases l : parallelNormalize k a with
  | none => simp [l] at left
  | some x =>
    cases r : parallelNormalize k b with
    | none => simp [r] at right
    | some y =>
      by_cases same : x.val = y.val
      · have cv : Conv a b := .trans (same ▸ x.property.1) (.sym y.property.1)
        simp [conversionFrom,l,r,same,cv]
      · have unequal : ¬ Conv a b := fun c => same (normal_unique x.property.2 y.property.2
          (.trans (.sym x.property.1) (.trans c y.property.1)))
        simp [conversionFrom,l,r,same,unequal]

#print axioms sufficient_budget
#print axioms comparison_exact
#print axioms iterate_reaches
#print axioms church_rosser
#print axioms normal_unique
#print axioms conversion_exact
end Risp.LF.Conversion
