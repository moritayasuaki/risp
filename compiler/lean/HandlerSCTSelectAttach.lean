import HandlerSCTSelectStages
import HandlerSCTSelectFix

/-!
Compile a single prefix terminal. Selector codewords and tag assignments
are bit vectors on the wire. Search in their original order and convert
only successful hits to a branch of the original forest.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Machine
open SingleTime

variable {I : Type} {x : I → Bits} {s : I → Bank} {ds : I → List BDD}
    {xs vars tests tags : I → List Var} {u v : I → Bits}

theorem Build.matchWords (ts : Build x tests) (vs : Build x vars) (w : Build x u)
    (as' : Build x tags) (d : Build x v) :
    Build x (fun i => Bank.matchesAt (tests i) (bindBits (vars i) (u i))
      (bindBits (tags i) (v i))) := by
  have k := mapperEl x tests
  have a := (vs.outer tests).boundBit (w.outer tests) k
  have b := (as'.outer tests).boundBit (d.outer tests) k
  exact ts.allEach (p := fun i t => bindBits (vars i) (u i) t ==
    bindBits (tags i) (v i) t) (a.eqb b)

private theorem pick_eq (tags : List Var) (a : Env) (rows : List Bits) (ds : List BDD) :
    (((rows.zip ds).find? (fun p => Bank.matchesAt tags a (bindBits tags p.1))).getD
      ([],BDD.leaf false)).2 = Bank.pickRoot tags a (rows.map (bindBits tags)) ds := by
  induction rows generalizing ds with
  | nil => rfl
  | cons w rows ih =>
    cases ds with
    | nil => rfl
    | cons d ds =>
      rw [List.zip_cons_cons,List.find?_cons,List.map_cons,Bank.pickRoot]
      cases Bank.matchesAt tags a (bindBits tags w) <;> simp [ih]

local instance : Inhabited BDD := ⟨.leaf false⟩


theorem Build.pickRoot (forest : Build x ds) (b : Build x tags)
    (cap : Small x (fun i => 2^(tags i).length)) (vs : Build x vars) (w : Build x u) :
    Build x (fun i => Bank.pickRoot (tags i) (bindBits (vars i) (u i))
      (cube (tags i)) (ds i)) := by
  let pairs := fun i => (Stages.assignments (tags i)).zip (ds i)
  have rows : Build x pairs := (b.assignments cap).zip forest
  have hit := rows.indexed (p := fun i p => Bank.matchesAt (tags i) (bindBits (vars i) (u i))
      (bindBits (tags i) p.1))
    ((b.outer pairs).matchWords (vs.outer pairs) (w.outer pairs)
      (b.outer pairs) (mapperEl x pairs).fst)
  refine (hit.getD (Build.const _ (([] : Bits),BDD.leaf false))).snd.eq ?_
  intro i
  rw [← Stages.assignments_eq (tags i)]
  exact pick_eq ..

theorem Build.selectBranch (forest : Build x ds) (tags : Build x (fun i => (s i).tags))
    (cap : Small x (fun i => 2^(s i).tags.length)) (vs : Build x vars) (w : Build x u) :
    Build x (fun i => Bank.branch (s i) (ds i) (bindBits (vars i) (u i))) :=
  (forest.append forest).pickRoot tags cap vs w

variable {t pre : I → List Var} {z : I → Var} {ws : I → List Bits}

theorem Build.matchInput (ts : Build x tests) (a : Build x t)
    (vs : Build x vars) (w : Build x u) :
    Build x (fun i => Bank.matchesAt (tests i) (fun v => (t i).contains v)
      (bindBits (vars i) (u i))) := by
  have k := mapperEl x tests
  have value := (vs.outer tests).boundBit (w.outer tests) k
  exact ts.allEach (p := fun i v => (t i).contains v == bindBits (vars i) (u i) v)
    (((a.outer tests).contains k).eqb value)


private theorem at_hit (s : Bank) (ds : List BDD) (z : Var) (pre vars : List Var)
    (ws : List Bits) (a : Env) (eq : s.words = ws.map (bindBits vars)) :
    let found := ws.find? (fun w => Bank.matchesAt s.core a (bindBits vars w))
    let c := bindBits vars (found.getD [])
    (if found.isSome then
      if Bank.matchesAt s.tail a c then BDD.leaf true
      else if c s.j && !a s.j && a z then Bank.fixBits a pre (s.branch ds c)
      else BDD.leaf false
    else BDD.leaf false) = s.attach ds z pre a := by
  rw [Bank.attach,eq,List.find?_map]
  simp only [Function.comp_def]
  cases ws.find? (fun w => Bank.matchesAt s.core a (bindBits vars w)) <;> rfl

theorem Build.attachCore (live : ∀ i, Live (ds i) (xs i)) (forest : Build x ds)
    (vs : Build x vars) (words : Build x ws) (eq : ∀ i, (s i).words = (ws i).map (bindBits (vars i)))
    (core : Build x (fun i => (s i).core)) (j : Build x (fun i => (s i).j))
    (tags : Build x (fun i => (s i).tags)) (cap : Small x (fun i => 2^(s i).tags.length))
    (p : Build x pre) (bit : Build x z) (a : Build x t) :
    Build x (fun i => Bank.attach (s i) (ds i) (z i) (pre i) (fun v => (t i).contains v)) := by
  have hit := words.indexed (p := fun i w => Bank.matchesAt (s i).core
    (fun v => (t i).contains v) (bindBits (vars i) w))
    ((core.outer ws).matchInput (a.outer ws) (vs.outer ws) (mapperEl x ws))
  have w := hit.getD (Build.const _ [])
  have exactWord := (j.cons tags).matchInput a vs w
  have enabled := ((vs.boundBit w j).and (a.contains j).not).and (a.contains bit)
  have tree := forest.selectBranch (s := s) tags cap vs w
  have data := a.fixBits p tree (fun i => (Bank.branch_small _ (live i) _).1)
  have low := Build.const x (BDD.leaf false)
  have high := Build.const x (BDD.leaf true)
  refine (hit.isSome.cond (exactWord.cond high (enabled.cond data low)) low).eq ?_
  intro i
  exact at_hit (s i) (ds i) (z i) (pre i) (vars i) (ws i) _ (eq i)


/-- Compile the terminal for a loaded bank. The enable bit must be
provided separately because an arbitrary storage order can place it
anywhere in its prefix. -/
theorem Build.attach (a : ∀ i, Bank.Storage (ds i) (xs i)) (forest : Build x ds)
    (vs : Build x (fun i => (a i).τ)) (n : Build x (fun i => count (ds i) + (ds i).length))
    (pre : Build x (fun i => (a i).pre)) (z : Build x (fun i => (a i).z)) (u : Build x t) :
    Build x (fun i => Bank.attach (a i).bank (ds i) (a i).z (a i).pre
      (fun v => (t i).contains v)) := by
  have order := Build.selectorOrder a vs n
  have radius := n.selectRadius
  have cut := order.length.sub (radius.add (Build.const _ 1))
  have core : Build x (fun i => (a i).bank.core) := order.take cut
  have j : Build x (fun i => (a i).bank.j) := (order.get? cut).getD (Build.const _ default)
  have tags : Build x (fun i => (a i).bank.tags) := order.drop (cut.add (Build.const _ 1))
  have size : Small x (fun i => count (ds i) + (ds i).length) :=
    n.size.mono (fun _ => by simp)
  have cap : Small x (fun i => 2^(a i).bank.tags.length) := by
    apply size.selectRadius.mono
    intro i
    rw [(a i).ready.2.1.tags]
    exact Nat.pow_le_pow_right (by decide) (by unfold Bank.scale; omega)
  have words : Build x (fun i => Machine.wordTable (Bank.scale (ds i))) := n.radiusWords
  exact Build.attachCore (s := fun i => (a i).bank) (fun i => (a i).live) forest vs words
    (fun i => (a i).ready.2.1.words.trans (wordTable_eq ..).symm) core j tags cap pre z u

#print axioms Build.pickRoot
#print axioms Build.attachCore
#print axioms Build.attach
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Machine
