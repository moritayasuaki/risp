import HandlerStringFlow
import HandlerGroupSemantics

/-! The symbolic and concrete runs have the same value shapes, function
identities and lexical slots. Their string contents agree in every world
that extends the current sequence of reads. -/
namespace Risp.HandlerGroup.Strings
open IOCompiler (Val)
open IOFront (Ty)
open List

section
variable (z : World)

private theorem realize_fold (xs : List Val) (f : Val) :
    realize z (xs.foldl Val.closed f) = (xs.map (realize z)).foldl Val.closed (realize z f) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, ih]; rfl

@[simp] theorem realize_packClosure (name : String) (xs : List Val) :
    realize z (IOCompiler.packClosure name xs) = IOCompiler.packClosure name (xs.map (realize z)) := by
  unfold IOCompiler.packClosure
  rw [realize_fold]
  rfl

@[simp] theorem lexicalClosure_realize (v : Val) :
    lexicalClosure (realize z v) = (lexicalClosure v).map (fun p => (p.1,p.2.map (realize z))) := by
  induction v with
  | closed f x ih _ =>
    simp only [realize, mapText, lexicalClosure, ih]
    cases lexicalClosure f <;> simp
  | _ => rfl

@[simp] theorem lexicalApply_realize (v : Val) (args : List Val) :
    lexicalApply (realize z v) (args.map (realize z)) =
      (lexicalApply v args).map (fun p => (p.1,p.2.map (realize z))) := by
  simp only [lexicalApply, lexicalClosure_realize]
  cases lexicalClosure v <;> simp

@[simp] theorem accepts_realize (ts : List Ty) (args : List Val) :
    accepts ts (args.map (realize z)) = accepts ts args := by
  induction ts generalizing args with
  | nil => cases args <;> rfl
  | cons t ts ih =>
    cases args with
    | nil => cases t <;> rfl
    | cons x xs =>
      cases t with
      | fnTy => simp [accepts, ih]
      | param => exact ih xs
      | str | word | unit | boolean => cases x <;> first | rfl | exact ih xs
      | _ => rfl

end

def Envs (w : World) (l l' : Locals) : Prop :=
  ∀ z : World, w <+: z → ∀ i, (l' i).map (realize z) = l i

variable {w z : World} {l l' : Locals} {xs ys us vs : List Val}

theorem Envs.mono (h : Envs w l l') (ext : w <+: z) : Envs z l l' :=
  fun _ more => h _ (ext.trans more)

theorem Rels.append (h : Rels w xs ys) (h' : Rels w us vs) : Rels w (xs ++ us) (ys ++ vs) :=
  fun z ext => by rw [List.map_append, h z ext, h' z ext]

theorem Rels.env (h : Rels w xs ys) : Envs w (fun i => xs[i]?) (fun i => ys[i]?) :=
  fun z ext i => by rw [← List.getElem?_map, h z ext]

theorem Rels.pack (h : Rels w xs ys) (name : String) :
    Rel w (IOCompiler.packClosure name xs) (IOCompiler.packClosure name ys) :=
  fun z ext => by rw [realize_packClosure, h z ext]

theorem Envs.capture (h : Envs w l l') (caps : List (Nat × Ty)) (z : World) (ext : w <+: z) :
    (captureValues l' caps).map (List.map (realize z)) = captureValues l caps := by
  induction caps with
  | nil => rfl
  | cons c cs ih =>
    unfold captureValues at *
    obtain ⟨i,t⟩ := c
    simp only [List.mapM_cons]
    rw [← h z ext i, ← ih]
    cases l' i <;> cases cs.mapM (fun (i,_) => l' i) <;> rfl

theorem Envs.captured (h : Envs w l l') {caps : List (Nat × Ty)}
    (a : captureValues l caps = some xs) (b : captureValues l' caps = some ys) :
    Rels w xs ys := by
  intro z ext
  simpa only [a,b,Option.map_some,Option.some.injEq] using h.capture caps z ext

theorem Rel.apply {x y : Val} (f : Rel w x y) (h : Rels w xs ys) (z : World) (ext : w <+: z) :
    (lexicalApply y ys).map (fun p => (p.1,p.2.map (realize z))) = lexicalApply x xs := by
  rw [← lexicalApply_realize, f z ext, h z ext]

/-- The word-equation interpreter can peel a literal. A read variable
represents a whole unknown word, never a single character. -/
private def peelKnown (n : Nat) (x : String) : DeepHandlers.Flow n n :=
  let s := value [] x
  if literal s = x then .done ⟨.str (literal (stringTail s)), .unit⟩ else .cutoff

/-- These requests are private control nodes in the symbolic tree.
A read takes a fresh name from the inspector. pathWithin carries two
symbolic texts to the equality solver. No host is run on this tree. -/
def absPrim (n : Nat) : Op → List Val → DeepHandlers.Flow n n
  | .add, [.word x, .word y] => .done ⟨.word (x+y), .unit⟩
  | .isZero, [.word x] => .done ⟨.boolean (x == 0), .unit⟩
  | .format, [.word x] => .done ⟨.str (literal (toString x)), .unit⟩
  | .concat, [.str x, .str y] => .done ⟨.str (Strings.join x y), .unit⟩
  | .equal, [.str x, .str y] => .ask (.pathWithin x y) (fun b => .done ⟨.boolean b, .unit⟩) none
  | .print, [.str _] | .eprint, [.str _] | .writeFile, [.str _,.str _] =>
    .ask (.print "") (fun _ => .done ⟨.unit, .unit⟩) none
  | .readLine, [] | .readFile, [.str _] => .ask .readLine (fun t => .done ⟨.str t, .unit⟩) none
  | .signalPending, [] => .ask .signalPending (fun b => .done ⟨.boolean b, .unit⟩) none
  | .tail, [.str x] => peelKnown n x
  | _, _ => .failed "invalid primitive arguments"

private theorem map_word {v : Val} {n : UInt32} :
    realize w v = .word n ↔ v = .word n := by cases v <;> simp [realize, mapText]

private theorem map_text {v : Val} {s : String} :
    realize w v = .str s ↔ ∃ t, v = .str t ∧ value w t = s := by
  cases v <;> simp [realize, mapText]

theorem prim_sim {horizon : Nat} (calls : HandlerRecursion.Calls Instance) (ρ : Env)
    (n site : Nat) (op : Op) (xs ys : List Val) (h : Rels w xs ys) :
    Sim horizon w (HandlerComposition.direct calls n (prim ρ site op xs)) (absPrim n op ys) := by
  have eq := h.here
  subst xs
  induction op, ys using absPrim.fun_cases with
  | case1 | case2 => exact .done (fun _ _ => rfl)
  | case3 => exact .done (fun _ _ => congrArg Val.str (value_literal ..))
  | case4 a b =>
    refine .done ?_
    intro z ext
    have sides := h z ext
    simp [mapText,realize] at sides
    simp [mapText,realize,sides.1,sides.2]
  | case5 a b =>
    refine .test (value w a == value w b) ?_ (.done (fun _ _ => rfl))
    intro z ext
    have sides := h z ext
    simp [mapText,realize] at sides
    rw [sides.1,sides.2]
  | case6 | case7 | case8 => exact .unitAsk fun _ => .done (fun _ _ => rfl)
  | case9 | case10 => exact .read id fun x => .done (Rel.read w x)
  | case11 => exact .signal fun _ => .done (fun _ _ => rfl)
  | case12 x =>
    simp only [absPrim, peelKnown]
    split
    · rename_i known
      have eq : value w x = value [] x := (congrArg (value w) known.symm).trans (value_literal ..)
      refine .done ?_
      intro z _
      simp [realize,mapText,eq]
    · exact .blocked
  | case13 op ys h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 =>
    rw [absPrim.eq_13 n op ys h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12, prim.eq_13]
    · exact .failed
    all_goals
      intros
      subst op
      simp_all [List.map_eq_cons_iff, map_word, map_text] <;> grind

#print axioms prim_sim
#print axioms accepts_realize
#print axioms Envs.capture
#print axioms Rel.apply
end Risp.HandlerGroup.Strings
