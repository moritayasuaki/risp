import IOFactorySound
import IOCEK
import Init.Data.List.Sort.Lemmas

/-! Ordered calls over a materialized list. The CEK continuation runs one call
and saves its value. The target folds the list with a left-to-right sequence of
effectful callbacks. Sorting first obtains all keys, then compares them purely. -/
namespace Risp.IOCollections
open IOEffects IOCompiler IOCompiler.Observation IORows IOFactoryRows

structure Plan (S A : Type) where
  args : S → Val → List Val
  save : S → Val → Val → S
  finish : S → A

def mapPlan : Plan (List Val) (List Val) :=
  ⟨fun _ x => [x], fun saved _ v => v :: saved, List.reverse⟩

def filterPlan : Plan (List Val) (List Val) :=
  ⟨fun _ x => [x], fun saved x keep => if keep = .boolean true then x :: saved else saved,
   List.reverse⟩

def foldPlan : Plan Val Val := ⟨fun acc x => [acc,x], fun _ _ v => v, id⟩

def sortByPlan (le : Val → Val → Bool) : Plan (List (Val × Val)) (List Val) :=
  ⟨fun _ x => [x], fun saved x key => (key,x) :: saved,
   fun saved => (saved.reverse.mergeSort (fun a b => le a.1 b.1)).map Prod.snd⟩

def step (plan : Plan S A) (d : Dispatch) (f : Val) (acc : S) (item : Val) : Tree S :=
  (applyFn d f (plan.args acc item)).bind fun result => .done (plan.save acc item result)

def vmLoop (step : S → Val → Tree S) (s : S) : List Val → Tree S
  | [] => .done s
  | x :: xs => (step s x).bind fun next => vmLoop step next xs

def nativeLoop (step : S → Val → Tree S) (s : S) (xs : List Val) : Tree S :=
  xs.foldl (fun t x => t.bind (step · x)) (.done s)

/-- Bind an arbitrary producer, including a failed call or a host request.
A native left fold preserves the continuation's ordering and failure boundary. -/
theorem ordered_fold (step : S → Val → Tree S) (xs : List Val) (t : Tree S) :
    xs.foldl (fun u x => u.bind (step · x)) t = t.bind (fun s => vmLoop step s xs) := by
  induction xs generalizing t with
  | nil => simp [vmLoop]
  | cons x xs ih => simp [List.foldl, ih, vmLoop, Tree.bind_assoc]

abbrev Operands (S : Type) := List Val × S × Val

def runWith (plan : Plan S A) (loop : (S → Val → Tree S) → S → List Val → Tree S)
    (d : Dispatch) (operands : Tree (Operands S)) : Tree A :=
  operands.bind fun (xs,acc,f) =>
    (loop (step plan d f) acc xs).bind fun result => .done (plan.finish result)

/-- All operands are evaluated once before entering the traversal, including on
an empty list. The seed computation can be pure for unary transformations. -/
def operands (items : Tree (List Val)) (seed : Tree S) (callback : Tree Val) : Tree (Operands S) :=
  items.bind fun xs => seed.bind fun acc => callback.bind fun f => .done (xs,acc,f)

def scheme (items seed callback : Summary) : Scheme :=
  items 0 ++ seed 0 ++ callback 0 ++ callback 1

theorem compile_correct (p : Program) (depth : Nat) (plan : Plan S A) (args : Tree (Operands S)) :
    runWith plan nativeLoop (native (compileProgram p) depth) args =
    runWith plan vmLoop (IOCEK.invoke p depth) args := by
  rw [native_eq_source, IOCEK.invoke_eq_source]
  simp only [runWith, nativeLoop, ordered_fold, Tree.bind_done]

theorem loop_bound (f : S → Val → Tree S) (row : Row) (inv : S → Prop) (xs : List Val)
    (body : ∀ s, inv s → ∀ x ∈ xs, Bounds row inv (f s x)) (s : S) (h : inv s) :
    Bounds row inv (vmLoop f s xs) := by
  induction xs generalizing s with
  | nil => exact h
  | cons x xs ih =>
    apply bounds_bind (body s h x List.mem_cons_self)
    exact fun s' hs => ih (fun a ha v hv => body a ha v (List.mem_cons_of_mem _ hv)) s' hs

/-- The accumulator invariant can retain the stage contracts of returned
closures. For fold it must include the initial seed and survive every step.
For filter and sorting it can track the contracts of the input elements. -/
theorem inferred (ds : Decls) (depth : Nat) (plan : Plan S A)
    (items seed callback : Summary) (ρ : Nat → StageRows) (args : Tree (Operands S))
    (inv : S → Prop) (post : A → Prop) (finished : ∀ s, inv s → post (plan.finish s))
    (context : Bounds (denote ρ (items 0 ++ seed 0 ++ callback 0)) (fun (xs,acc,f) =>
      inv acc ∧ f ∈ callbacks f ∧ ValOK ds (fun k => denote ρ (callback (k+1))) f ∧
      (∀ s, inv s → ∀ x ∈ xs, ValidArgs (addressTaken ds) (plan.args s x)) ∧
      (∀ s, inv s → ∀ x ∈ xs, ∀ v, ValOK ds (fun k => denote ρ (callback (k+2))) v →
        inv (plan.save s x v))) args) :
    let p := fun n => ds.lookup n
    let row := denote ρ (scheme items seed callback)
    Bounds row post (runWith plan vmLoop (IOCEK.invoke p depth) args) ∧
    Bounds row post (runWith plan nativeLoop (native (compileProgram p) depth) args) := by
  dsimp only
  rw [compile_correct, IOCEK.invoke_eq_source, and_self]
  let row := denote ρ (scheme items seed callback)
  have opSub : denote ρ (items 0 ++ seed 0 ++ callback 0) ⊆ row := by
    intro op mem; simp [row,scheme,denote] at mem ⊢; grind
  have cbSub : denote ρ (callback 1) ⊆ row := by
    intro op mem; simp [row,scheme,denote] at mem ⊢; grind
  apply bounds_bind (widen opSub (fun _ h => h) _ context)
  rintro ⟨xs,acc,f⟩ ⟨hstart,member,ok,valid,save⟩
  apply bounds_bind (loop_bound _ row inv xs ?_ acc hstart)
  · exact finished
  · intro s hs x hx
    apply bounds_bind (widen cbSub (fun _ h => h) _ (ok.call f member depth _ (valid s hs x hx)))
    exact fun v hv => save s hs x hx v hv

/-- A collection operation reports the same ordered requests, values, failures
and final host state in the two models, including the visible prefix on error. -/
theorem observations (p : Program) (depth : Nat) (plan : Plan S A) (args : Tree (Operands S))
    (h : Handler σ) (s : σ) :
    observe h (runWith plan nativeLoop (native (compileProgram p) depth) args) s =
    observe h (runWith plan vmLoop (IOCEK.invoke p depth) args) s := by
  rw [compile_correct]

/-- map can create a list of functions. The input callback's *next* stage
bounds invoking any function in a successful result; the map step itself only
uses the current stage. No captures need to be erased. -/
theorem map_returns (ds : Decls) (depth : Nat) (rows : StageRows) (cb : Val) (xs : List Val)
    (valid : ValidArgs (addressTaken ds) xs) (ok : ValOK ds rows cb) (member : cb ∈ callbacks cb) :
    Bounds (rows 0) (fun vs => ∀ f ∈ vs, ValOK ds (fun i => rows (i+1)) f)
      ((vmLoop (step mapPlan (source (fun n => ds.lookup n) depth) cb) [] xs).bind
        fun vs => .done vs.reverse) := by
  let inv := fun (vs : List Val) => ∀ f ∈ vs, ValOK ds (fun i => rows (i+1)) f
  apply bounds_bind (loop_bound _ _ inv xs ?_ [] (by simp [inv]))
  · intro rev h f hf
    exact h f (by simpa using hf)
  · intro acc ha item hx
    have admissible : ValidArgs (addressTaken ds) [item] := by
      intro x found
      have eq : x = item := by simpa using found
      exact eq ▸ valid item hx
    apply bounds_bind (ok.call cb member depth [item] admissible)
    intro value good f found
    cases List.mem_cons.mp found with
    | inl eq => exact eq ▸ good
    | inr tail => exact ha f tail

/-- Sorting only rearranges the stored records. Any two equal-key records in
the input remain in their original order in the sorted output. -/
theorem sortBy_stable (le : Val → Val → Bool) (key a b : Val) (saved : List (Val × Val))
    (trans : ∀ x y z, le x y → le y z → le x z) (total : ∀ x y, le x y || le y x)
    (earlier : List.Sublist [(key,a),(key,b)] saved.reverse) :
    List.Sublist [a,b] ((sortByPlan le).finish saved) := by
  have reflexiveKey : le key key := by simpa using total key key
  exact (List.pair_sublist_mergeSort (le := fun x y : Val × Val => le x.1 y.1)
    (fun x y z => trans x.1 y.1 z.1) (fun x y => total x.1 y.1) reflexiveKey earlier).map Prod.snd

end Risp.IOCollections
