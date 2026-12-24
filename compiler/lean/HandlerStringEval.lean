import HandlerDescent
import HandlerSCT
import HandlerStringActions
import HandlerStringInspect

/-!
Symbolic evaluation follows the checked definitions by well-founded
descent or to an explicitly requested depth. It retains callback identities, U32
counts, Boolean results and all operation keys. Text values retain literal parts
and references to dynamically allocated reads. The abstraction is never used to predict concrete I/O.
-/
namespace Risp.HandlerGroup
open IOCompiler (Val)
open IOFront (Ty)
open HandlerRecursion (Calls)
open HandlerComposition (direct unfoldGroup lowerGroup)
open HandlerExtension (Family)
namespace Strings

private abbrev Tree (n : Nat) := DeepHandlers.Flow n n

private def ret (n : Nat) (v : Val) : Tree n := .done ⟨v,.unit⟩
private def thenDo (t : Tree n) (k : Val → Tree n) : Tree n :=
  DeepHandlers.bind t fun x => k x.value

private def call (calls : Calls Instance) (n : Nat) (k : Key) (xs : List Val) : Tree n :=
  thenDo (calls (k,xs) n) (ret n)

private def invoke (s : Flow) (calls : Calls Instance) (n : Nat)
    (choices : Uses) (ops : List Uses) (fn : Val) (xs : List Val) : Tree n :=
  match lexicalApply fn xs with
  | some (name,vs) =>
    if name ∈ choices.value then call calls n (name,s.saved name ++ ops.map Uses.value) vs
    else .failed "callback outside call site"
  | none => .failed "expected callback"

mutual
  private def evalExpr (calls : Calls Instance) (s : Flow) (c : Context)
      (locals : Locals) (n : Nat) : Expr → Tree n
    | .lit v => ret n (mapText literal v)
    | .localVar i => match locals i with
      | some v => ret n v
      | none => .failed "missing local"
    | .op op _ xs => evalArgs calls s c locals n xs (absPrim n op)
    | .call name _ xs => evalArgs calls s c locals n xs (call calls n (directKey s c name xs))
    | .fnVal name .. => ret n (.fnVal name)
    | .lambda site caps .. => match captureValues locals caps with
      | none => .failed "missing capture"
      | some saved => ret n (IOCompiler.packClosure (lambdaName site) saved)
    | .invoke _ f xs =>
      thenDo (evalExpr calls s c locals n f) fun fn =>
        evalArgs calls s c locals n xs (invoke s calls n (flow s c f) (flowList s c xs) fn)
    | .branch test yes no =>
      thenDo (evalExpr calls s c locals n test) fun v =>
        match v with
        | .boolean true => evalExpr calls s c locals n yes
        | .boolean false => evalExpr calls s c locals n no
        | _ => .failed "expected Bool"
    | .letIn i _ v rest =>
      thenDo (evalExpr calls s c locals n v) fun x =>
        evalExpr calls s (assign c i (flow s c v).value)
          (fun j => if i == j then some x else locals j) n rest
    | .block xs => evalSeq calls s c locals n .unit xs
    | .perform site op xs =>
      evalArgs calls s c locals n xs (fun vs => .request site op.key vs (ret n))
    | .handle body arms _ =>
      absScope n (evalExpr calls s c locals n body) arms (evalArms calls s c locals n arms)

  private def evalArms (calls : Calls Instance) (s : Flow) (c : Context)
      (locals : Locals) (n : Nat) : List Arm → String → AbstractActions n
    | [], _ => ⟨0, fun _ _ => .failed "unknown operation", fun _ _ => .failed "unknown operation"⟩
    | .mk op site pre reply post caps saved :: more, k =>
      if k == op.key then
        let env := armEnv s c op caps
        absAction n locals site caps saved
          (fun vs i => evalSeq calls s env vs (i+1) .unit pre)
          (fun vs i => evalExpr calls s env vs (i+1) reply)
          (fun vs x => evalSeq calls s (afterEnv s env saved site) vs n x post)
      else evalArms calls s c locals n more k

  private def evalSeq (calls : Calls Instance) (s : Flow) (c : Context)
      (locals : Locals) (n : Nat) (last : Val) : List Expr → Tree n
    | [] => ret n last
    | x :: xs => thenDo (evalExpr calls s c locals n x) fun v => evalSeq calls s c locals n v xs

  private def evalArgs (calls : Calls Instance) (s : Flow) (c : Context)
      (locals : Locals) (n : Nat) : List Expr → (List Val → Tree n) → Tree n
    | [], k => k []
    | x :: xs, k => thenDo (evalExpr calls s c locals n x) fun v =>
      evalArgs calls s c locals n xs fun vs => k (v::vs)
end

private def Related (horizon : Nat) (a b : Calls Instance) : Prop :=
  ∀ (w : World) key xs ys, Rels w xs ys → ∀ n, Sim horizon w (a (key,xs) n) (b (key,ys) n)

variable {horizon : Nat}

private theorem call_sim {a b : Calls Instance} (h : Related horizon a b) (ρ : Env) (n : Nat)
    (key : Key) {w : World} {xs ys : List Val} (args : Rels w xs ys) :
    Sim horizon w (direct a n (HandlerComposition.Term.call (rows := signatures ρ) (key,xs)))
      (call b n key ys) :=
  (h w key xs ys args n).bind fun _ _ _ _ rel => .done rel

private theorem invoke_sim {a b : Calls Instance} (h : Related horizon a b) (s : Flow)
    (ρ : Env) (n : Nat) (choices : Uses) (ops : List Uses)
    {w : World} {x y : Val} {xs ys : List Val} (fn : Rel w x y) (args : Rels w xs ys) :
    Sim horizon w (direct a n (dispatch s lexicalApply ρ choices ops x xs))
      (invoke s b n choices ops y ys) := by
  unfold invoke dispatch
  rw [← fn.apply args w List.prefix_rfl]
  cases app : lexicalApply y ys with
  | none => exact .failed
  | some pair =>
    obtain ⟨name,vs⟩ := pair
    by_cases hit : name ∈ choices.value
    · simp only [Option.map_some,hit,↓reduceDIte,↓reduceIte]
      refine call_sim h ρ n _ ?_
      intro z ext
      have eq := (fn.apply args z ext).trans (fn.apply args w List.prefix_rfl).symm
      simpa [app] using eq
    · simp [hit]
      exact .failed

private theorem update {w : World} {l l' : Locals} {x y : Val}
    (hl : Envs w l l') (rel : Rel w x y) (i : Nat) :
    Envs w (fun j => if i == j then some x else l j)
      (fun j => if i == j then some y else l' j) := by
  intro z ext j
  by_cases eq : i = j <;> simp [eq,hl z ext,rel z ext]

private theorem choose_sim {w : World} {calls : Calls Instance} {n : Nat} {ρ r t} {test : Bool}
    {yes : Unit → Actions ρ r} {no : Unit → Actions ρ t} {p q : AbstractActions n}
    (left : ActionsSim horizon w calls n (yes ()) p) (right : ActionsSim horizon w calls n (no ()) q) :
    ActionsSim horizon w calls n (chooseAction test yes no) (if test then p else q) := by
  cases test
  · exact right
  · exact left

mutual
  private theorem eval_sim {a b : Calls Instance} (h : Related horizon a b)
      (s : Flow) (c : Context) (ρ : Env) {w : World} {l l' : Locals} (hl : Envs w l l')
      (n : Nat) (e : Expr) :
      Sim horizon w (direct a n (elaborate s c lexicalApply ρ l e)) (evalExpr b s c l' n e) := by
    cases e with
    | lit v => exact .done (Rel.literal w v)
    | fnVal => exact .done (fun _ _ => rfl)
    | localVar i =>
      simp only [elaborate,evalExpr]
      rw [← hl w List.prefix_rfl i]
      cases slot : l' i with
      | none => exact .failed
      | some y =>
        refine .done ?_
        intro z ext
        have eq := (hl z ext i).trans (hl w List.prefix_rfl i).symm
        rw [slot] at eq
        exact Option.some.inj eq
    | lambda site caps ps r body =>
      simp only [elaborate,evalExpr]
      rw [← hl.capture caps w List.prefix_rfl]
      cases cap : captureValues l' caps with
      | none => exact .failed
      | some vs =>
        have found := (hl.capture caps w List.prefix_rfl).symm
        rw [cap] at found
        exact .done ((hl.captured found cap).pack _)
    | op op site xs =>
      exact args_sim h s c ρ hl n xs _ _ (fun _ _ => prim_sim a ρ n site op)
    | call name ts xs =>
      exact args_sim h s c ρ hl n xs _ _
        (fun _ _ _ _ => call_sim h ρ n (directKey s c name xs))
    | invoke ty f xs =>
      simp only [elaborate,evalExpr,direct,thenDo]
      refine (eval_sim h s c ρ hl n f).bind ?_
      intro z ext x y rel
      exact args_sim h s c ρ (hl.mono ext) n xs _ _
        (fun _ more _ _ => invoke_sim h s ρ n _ _ (rel.mono more))
    | branch test yes no =>
      simp only [elaborate,evalExpr,direct,thenDo]
      refine (eval_sim h s c ρ hl n test).bind ?_
      intro z ext x y rel
      rw [← rel.here]
      cases y.value with
      | boolean v =>
        cases v
        · exact eval_sim h s c ρ (hl.mono ext) n no
        · exact eval_sim h s c ρ (hl.mono ext) n yes
      | _ => exact .failed
    | letIn i ty v rest =>
      simp only [elaborate,evalExpr,direct,thenDo]
      refine (eval_sim h s c ρ hl n v).bind ?_
      intro z ext x y rel
      exact eval_sim h s _ ρ (update (hl.mono ext) rel i) n rest
    | block xs => exact seq_sim h s c ρ hl n .unit .unit (fun _ _ => rfl) xs
    | perform site op xs =>
      simp only [elaborate,evalExpr]
      exact args_sim h s c ρ hl n xs _ _ fun _ _ _ _ args =>
        .request args fun _ _ _ _ rel => .done rel
    | handle body arms answer =>
      simp only [elaborate,evalExpr]
      exact scope_sim (eval_sim h s c ρ hl n body)
        (arms_sim h s c ρ hl n answer arms)

  private theorem arms_sim {a b : Calls Instance} (h : Related horizon a b)
      (s : Flow) (c : Context) (ρ : Env) {w : World} {l l' : Locals} (hl : Envs w l l')
      (n : Nat) (answer : Ty) (arms : List Arm) (k : String) :
      ActionsSim horizon w a n (elaborateArms s c lexicalApply ρ l answer arms k)
        (evalArms b s c l' n arms k) := by
    cases arms with
    | nil => exact ⟨fun _ _ _ _ _ _ => .failed, fun _ _ _ _ _ _ _ _ => .failed⟩
    | cons arm more =>
      cases arm with
      | mk op site pre reply post caps saved =>
        rw [elaborateArms,evalArms]
        refine choose_sim ?_ ?_
        · refine action_sim hl ?_ ?_ ?_
          · exact fun _ _ _ _ he i => seq_sim h s _ ρ he (i+1) .unit .unit (fun _ _ => rfl) pre
          · exact fun _ _ _ _ he i => eval_sim h s _ ρ he (i+1) reply
          · exact fun _ _ _ _ he v v' rel => seq_sim h s _ ρ he n v v' rel post
        · exact arms_sim h s c ρ hl n answer more k

  private theorem seq_sim {a b : Calls Instance} (h : Related horizon a b)
      (s : Flow) (c : Context) (ρ : Env) {w : World} {l l' : Locals} (hl : Envs w l l')
      (n : Nat) (v v' : Val) (hv : Rel w v v') (xs : List Expr) :
      Sim horizon w (direct a n (sequence s c lexicalApply ρ l v xs)) (evalSeq b s c l' n v' xs) := by
    cases xs with
    | nil => exact .done hv
    | cons x xs =>
      simp only [sequence,evalSeq,direct,thenDo]
      refine (eval_sim h s c ρ hl n x).bind ?_
      intro z ext x y rel
      exact seq_sim h s c ρ (hl.mono ext) n x.value y.value rel xs

  private theorem args_sim {a b : Calls Instance} (h : Related horizon a b)
      (s : Flow) (c : Context) (ρ : Env) {w : World} {l l' : Locals} (hl : Envs w l l')
      (n : Nat) (xs : List Expr) {r} (f : List Val → Body ρ r) (g : List Val → Tree n)
      (step : ∀ z, w <+: z → ∀ vs vs', Rels z vs vs' → Sim horizon z (direct a n (f vs)) (g vs')) :
      Sim horizon w (direct a n (arguments s c lexicalApply ρ l xs f))
        (evalArgs b s c l' n xs g) := by
    cases xs with
    | nil => exact step w List.prefix_rfl [] [] (fun _ _ => rfl)
    | cons x xs =>
      simp only [arguments,evalArgs,direct,thenDo]
      refine (eval_sim h s c ρ hl n x).bind ?_
      intro z ext v v' rel
      exact args_sim h s c ρ (hl.mono ext) n xs _ _
        (fun _ more _ _ args => step _ (ext.trans more) _ _ ((rel.mono more).cons args))
end

/-- One step is shared between explicit finite previews and the
well-founded symbolic interpreter. -/
private def body {m} (sol : Solution m) (calls : Calls Instance) : Calls Instance :=
  fun (k,vs) n =>
    match m.functions.find? (·.name == k.1) with
    | none => .failed "unknown function"
    | some d =>
      if k ∈ sol.analysis.data.keys then
        if accepts d.params vs then
          evalExpr calls sol.analysis.data (context k.2) (fun i => vs[i]?) n d.body
        else .failed "invalid function arguments"
      else .failed "call outside checked contexts"

private theorem body_sim {m} (sol : Solution m) {a b : Calls Instance}
    (ih : Related horizon a b) :
    Related horizon (fun i n => direct a n (sol.lexical i)) (body sol b) := by
  intro w k vs vs' rel n
  simp only [body]
  conv =>
    lhs
    arg 3
    unfold Solution.lexical Solution.withResolver
  dsimp only
  split
  · rename_i found
    simp [found]
    exact .failed
  · rename_i d found
    have same : accepts d.params vs' = accepts d.params vs :=
      (accepts_realize w d.params vs').symm.trans (congrArg (accepts d.params) rel.here)
    simp only [found,same]
    split
    · split
      · exact eval_sim ih _ _ _ rel.env _ _
      · exact .failed
    · exact .failed

private def abstractCalls {m} (sol : Solution m) : Nat → Calls Instance
  | 0 => fun _ _ => .cutoff
  | depth+1 => body sol (abstractCalls sol depth)

private theorem calls_sim {m} (sol : Solution m) (depth : Nat) :
    Related 0 (unfoldGroup sol.lexical depth) (abstractCalls sol depth) := by
  induction depth with
  | zero => exact fun _ _ _ _ _ _ => .cutoff
  | succ depth ih => exact body_sim sol ih

/-- For every finite approximation the marked tree either covers the
concrete call or records exactly where that approximation stopped.
The well-founded evaluator itself receives no horizon. -/
private theorem descent_sim {m} (sol : Solution m) (horizon : Nat) (path : Descent.Path)
    (level left : Nat) (sum : level + left = horizon) :
    Related horizon (unfoldGroup sol.lexical left)
      (Descent.unfold (body sol) path level) := by
  induction left generalizing path level with
  | zero =>
    intro w k vs vs' rel n
    rw [Descent.unfold_eq]
    dsimp only
    split
    · exact .beyond (by omega)
    · exact .blocked
  | succ left ih =>
    intro w k vs vs' rel n
    rw [Descent.unfold_eq]
    dsimp only
    split
    · apply Sim.enter
      exact body_sim sol (ih _ (level+1) (by omega)) w k vs vs' rel n
    · exact .blocked

/-- The call height is an output of structural inspection, never a
resource supplied to the recursive search. -/
def derive {m} (sol : Solution m) (args : List Val) : Option Nat :=
  height feasible (Descent.unfold (body sol) (Descent.start m) 0
    (sol.graph.startKey,args.map (mapText literal)) 0)

theorem derived {m} (sol : Solution m) (args : List Val) (depth : Nat)
    (ok : derive sol args = some depth) :
    GuardFree (unfoldGroup sol.lexical depth (sol.graph.startKey,args) 0) := by
  refine height_sound feasible feasible_of_holds (horizon := depth) ?_ ok (Nat.le_refl _)
  refine descent_sim sol depth (Descent.start m) 0 depth (Nat.zero_add _) []
    sol.graph.startKey args _ ?_ 0
  intro z _
  simp [List.map_map,Function.comp_def]

#print axioms derived

def abstraction {m} (sol : Solution m) (vs : List Val) (depth : Nat) : Tree 0 :=
  abstractCalls sol depth (sol.graph.startKey,vs.map (mapText literal)) 0

theorem simulates {m} (sol : Solution m) (args : List Val) (depth : Nat) :
    Sim 0 [] (unfoldGroup sol.lexical depth (sol.graph.startKey,args) 0)
      (abstraction sol args depth) := by
  refine calls_sim sol depth [] sol.graph.startKey args _ ?_ 0
  intro z _
  simp [List.map_map,Function.comp_def]

/-- Every possible concrete reply sequence is covered, including
values returned by recursive, indirect and resumed calls. -/
theorem covers {m} (sol : Solution m) (args : List Val) (depth : Nat)
    (ok : check feasible (abstraction sol args depth) = true) :
    GuardFree (unfoldGroup sol.lexical depth (sol.graph.startKey,args) 0) :=
  check_sound feasible feasible_of_holds (simulates sol args depth) ok

#print axioms simulates
#print axioms covers
end Strings

def Solution.family {m} (sol : Solution m) : Family sol.row where
  params := sol.graph.root.params
  callbacks := inputs m sol.graph.root
  source vs depth := unfoldGroup sol.lexical depth (sol.graph.startKey,vs) 0
  program vs depth := HandlerRecursion.compile (lowerGroup sol.linked) depth (sol.graph.startKey,vs)
  checkPaths args depth := Strings.check Strings.feasible (Strings.abstraction sol args depth)
  covers := Strings.covers sol
  derive := Strings.derive sol
  derived := Strings.derived sol
  adaptive := InputRank.complete sol
  ordering := ⟨fun _ => SizeChange.ordering sol⟩
  correct vs depth := by
    rw [sol.linked_eq, HandlerRecursion.recursive_lowering, HandlerComposition.lexical_unfolding]
  admits vs depth := HandlerRecursion.admits (group := lowerGroup sol.linked)
    (rows := signatures sol.rows) (fun i => HandlerComposition.lower_admits (sol.linked i))
    depth (sol.graph.startKey,vs)
  refines vs a b le := by
    rw [← HandlerComposition.lexical_unfolding, ← HandlerComposition.lexical_unfolding]
    exact HandlerRecursion.chain _ le _ _

end Risp.HandlerGroup
