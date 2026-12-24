import HandlerGroupFlow

/-! Simultaneous row inference for direct and indirect recursive calls.
The solver must produce a checked solution for every definition. Its
iteration budget is independent of the execution depth. -/
namespace Risp.HandlerGroup
open EffectHandlers (Label Row residual)

abbrev Env := Key → Row

def Op.effects : Op → Row
  | .print => [.host .print]
  | .eprint => [.host .eprint]
  | .readLine => [.host .readLine]
  | .writeFile => [.host .writeFile]
  | .readFile => [.host .readFile]
  | .signalPending => [.host .signalPending]
  | _ => []

def handles (arms : List Arm) (key : String) : Bool := arms.any (fun a => key == a.op.key)
abbrev ArmRows := String → Row × Row

/-- One mask for the whole handler. A clause contributes its own unmasked
prefix, reply and suffix. Sibling clauses cannot catch each other's work. -/
def mask (arms : List Arm) (body : Row) (rows : ArmRows) :=
  (residual (handles arms) body.eraseDups (fun k => (rows k).1 ++ (rows k).2)).eraseDups

def invocation (ks : List Key) (env : Env) : Row := (ks.flatMap env).eraseDups

theorem target_row {ks : List Key} {k} (hit : k ∈ ks) (env : Env) :
    env k ⊆ invocation ks env := by
  intro label mem
  exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨k,hit,mem⟩)

mutual
  def infer (s : Flow) (c : Context) (env : Env) : Expr → Row
    | .lit _ | .localVar _ | .fnVal .. | .lambda .. => []
    | .invoke _ f xs =>
      infer s c env f ++ (inferList s c env xs ++ invocation (indirectKeys s c f xs) env)
    | .op kind _ args => inferList s c env args ++ kind.effects
    | .call name _ args => inferList s c env args ++ env (directKey s c name args)
    | .branch test yes no => infer s c env test ++ (infer s c env yes ++ infer s c env no)
    | .letIn i _ value rest =>
      infer s c env value ++ infer s (assign c i (flow s c value).value) env rest
    | .block xs => inferList s c env xs
    | .perform _ op args => inferList s c env args ++ [.operation op.key]
    | .handle body arms answer =>
      mask arms (infer s c env body) (inferArms s c env answer arms)
  def inferList (s : Flow) (c : Context) (env : Env) : List Expr → Row
    | [] => []
    | x :: xs => infer s c env x ++ inferList s c env xs
  def inferArms (s : Flow) (c : Context) (env : Env) (answer : IOFront.Ty) :
      List Arm → ArmRows
    | [] => fun _ => ([],[])
    | .mk op site pre reply post caps saved :: more => fun k =>
      if k == op.key then
        let localCtx := armEnv s c op caps
        (inferList s localCtx env pre ++ infer s localCtx env reply,
          inferList s (afterEnv s localCtx saved site) env post)
      else inferArms s c env answer more k
end

theorem dedup (r : Row) : r ⊆ r.eraseDups := fun _ h => List.mem_eraseDups.mpr h

private theorem append_sub {a b c d : Row} (l : a ⊆ b) (r : c ⊆ d) : a ++ c ⊆ b ++ d :=
  List.append_subset.mpr ⟨l.trans (List.subset_append_left ..), r.trans (List.subset_append_right ..)⟩

private theorem mask_sub {a b : Row} {p q : ArmRows} (arms : List Arm) (ab : a ⊆ b)
    (pq : ∀ k, (p k).1 ⊆ (q k).1 ∧ (p k).2 ⊆ (q k).2) :
    mask arms a p ⊆ mask arms b q := by
  intro label mem
  obtain ⟨k,hit,seen⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp mem)
  apply List.mem_eraseDups.mpr
  refine List.mem_flatMap.mpr ⟨k,dedup _ (ab (List.mem_eraseDups.mp hit)),?_⟩
  cases k with
  | host => exact seen
  | operation op =>
    cases h : handles arms op <;> simp only [h, Bool.false_eq_true, ↓reduceIte] at seen ⊢
    · exact seen
    · exact append_sub (pq op).1 (pq op).2 seen

abbrev Below (a b : Env) := ∀ k, a k ⊆ b k

private theorem invocation_mono {a b} (sub : Below a b) (ks : List Key) :
    invocation ks a ⊆ invocation ks b := by
  intro label mem
  obtain ⟨k,hit,found⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp mem)
  exact target_row hit b (sub k found)

mutual
  theorem infer_mono {s : Flow} {c : Context} {a b} (sub : Below a b) (expr : Expr) :
      infer s c a expr ⊆ infer s c b expr := by
    cases expr with
    | lit | localVar | lambda | fnVal => exact List.Subset.refl _
    | invoke _ f xs =>
      exact append_sub (infer_mono sub f) (append_sub (list_mono sub xs) (invocation_mono sub _))
    | call name _ xs => exact append_sub (list_mono sub xs) (sub _)
    | op _ _ xs => exact append_sub (list_mono sub xs) (List.Subset.refl _)
    | block xs => exact list_mono sub xs
    | letIn _ _ v k => exact append_sub (infer_mono sub v) (infer_mono sub k)
    | branch cond yes no =>
      exact append_sub (infer_mono sub cond) (append_sub (infer_mono sub yes) (infer_mono sub no))
    | perform _ _ xs => exact append_sub (list_mono sub xs) (List.Subset.refl _)
    | handle body arms answer =>
      exact mask_sub arms (infer_mono sub body) (arms_mono sub answer arms)
  theorem list_mono {s : Flow} {c : Context} {a b} (sub : Below a b) (xs : List Expr) :
      inferList s c a xs ⊆ inferList s c b xs := by
    cases xs with
    | nil => exact List.Subset.refl _
    | cons x rest => exact append_sub (infer_mono sub x) (list_mono sub rest)
  theorem arms_mono {s : Flow} {c : Context} {a b} (sub : Below a b) (answer : IOFront.Ty)
      (arms : List Arm) (k : String) :
      (inferArms s c a answer arms k).1 ⊆ (inferArms s c b answer arms k).1 ∧
      (inferArms s c a answer arms k).2 ⊆ (inferArms s c b answer arms k).2 := by
    cases arms with
    | nil => exact ⟨List.Subset.refl _, List.Subset.refl _⟩
    | cons arm more =>
      cases arm with
      | mk op _ pre reply post caps saved =>
        simp only [inferArms]
        split
        · exact ⟨append_sub (list_mono sub pre) (infer_mono sub reply), list_mono sub post⟩
        · exact arms_mono sub answer more k
end

def required (m : Module) (s : Flow) (ρ : Env) (k : Key) : Row :=
  match m.functions.find? (·.name == k.1) with
  | none => []
  | some d => infer s (context k.2) ρ d.body

def Valid (m : Module) (s : Flow) (ρ : Env) := ∀ k ∈ s.keys, required m s ρ k ⊆ ρ k
instance (m : Module) (s : Flow) (ρ : Env) : Decidable (Valid m s ρ) := by
  unfold Valid
  infer_instance

structure Solution (m : Module) where
  graph : Plan m
  analysis : Analysis m graph
  rows : Env
  valid : Valid m analysis.data rows
  least : ∀ alt, Valid m analysis.data alt → Below rows alt

/-- The bound covers the entire body of each callee along a finite path,
including bodies reached only through recursive callback transfers. -/
theorem Solution.path_row {m} (sol : Solution m) {k : Key} {d : Defn}
    (path : Path sol.graph sol.analysis.data k)
    (found : m.functions.find? (·.name == k.1) = some d) :
    infer sol.analysis.data (context k.2) sol.rows d.body ⊆ sol.rows k := by
  have ok := sol.valid k (sol.analysis.reaches path)
  rwa [required,found] at ok

def Solution.row {m} (sol : Solution m) : Row := sol.rows sol.graph.startKey

private def table (m : Module) (s : Flow) (ρ : Env) : List (Key × Row) :=
  s.keys.map fun k => (k,(required m s ρ k).eraseDups)

private def step (m : Module) (s : Flow) (ρ : Env) : Env :=
  let data := table m s ρ
  fun k => (data.lookup k).getD []

private theorem step_below {m : Module} {s : Flow} {ρ alt} (below : Below ρ alt)
    (ok : Valid m s alt) : Below (step m s ρ) alt := by
  intro key x mem
  unfold step at mem
  cases found : (table m s ρ).lookup key with
  | none => simp [found] at mem
  | some r =>
    rw [found] at mem
    obtain ⟨_,_,eqList,_⟩ := List.lookup_eq_some_iff.mp found
    have pair : (key,r) ∈ table m s ρ := by rw [eqList]; simp
    obtain ⟨k,seen,eq⟩ := List.mem_map.mp pair
    cases eq
    apply ok key seen
    have sub : required m s ρ key ⊆ required m s alt key := by
      unfold required
      split
      · exact List.Subset.refl _
      · exact infer_mono below _
    exact sub (List.mem_eraseDups.mp mem)

private def solve (m : Module) (p : Plan m) (a : Analysis m p) (ρ : Env)
    (least : ∀ alt, Valid m a.data alt → Below ρ alt) : Nat → Except String (Solution m)
  | 0 => .error "handler effect rows did not converge"
  | fuel+1 =>
    if h : Valid m a.data ρ then .ok ⟨p,a,ρ,h,least⟩
    else solve m p a (step m a.data ρ) (fun alt ok => step_below (least alt ok) ok) fuel

def solveRows (m : Module) (d : Defn) : Except String (Solution m) := do
  let p ← plan m d
  let a ← analyzeGroup p
  solve m p a (fun _ => []) (fun _ _ _ => List.nil_subset _)
    (a.data.keys.length * (6 + m.keys.length) + 1)

#print axioms Solution.path_row
#print axioms infer_mono
#print axioms step_below
end Risp.HandlerGroup
