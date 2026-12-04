import ScriptingScalars
import CoreReader
import StringLiterals
import EditorChange
import EditorSearch
import Lean.Data.Json

open Lean
namespace Risp.Editor.Wire

private def sortOf : String → Except String SortTag
  | "type" => .ok .typeSlot
  | "expr" => .ok .expression
  | _ => .error "unknown hole sort"

/-- An atom printed without quoting has to be one lexical atom of the
    ordinary reader, including its ASCII and word-range restrictions. -/
def atomText (s : String) : Except String String :=
  let numeral := (Risp.LastUse.Front.numeral s).any (· < 2^32)
  if Risp.LastUse.Front.validSymbol s || s == "#t" || s == "#f" || numeral || ScriptingScalars.numericAtom s then
    .ok s
  else .error "invalid Risp atom"

theorem accepted_atom (ok : atomText s = .ok text) : text = s ∧
    (Risp.LastUse.Front.validSymbol s = true ∨ s = "#t" ∨ s = "#f" ∨
      (∃ n, Risp.LastUse.Front.numeral s = some n ∧ n < 2^32) ∨ ScriptingScalars.numericAtom s = true) := by
  simp only [atomText] at ok
  split at ok <;> try contradiction
  rename_i spell
  cases ok
  refine ⟨rfl,?_⟩
  simp only [Bool.or_eq_true,beq_iff_eq] at spell
  rcases spell with (((id | t) | f) | num) | scalar
  · exact Or.inl id
  · exact Or.inr (Or.inl t)
  · exact Or.inr (Or.inr (Or.inl f))
  · right; right; right; left
    cases result : Risp.LastUse.Front.numeral s with
    | none => simp [result] at num
    | some n => exact ⟨n,rfl,by simpa [result] using num⟩
  · exact Or.inr (Or.inr (Or.inr (Or.inr scalar)))

private def decode : Nat → Json → Except String Draft
  | 0, _ => .error "draft exceeds input depth"
  | _+1, .str s => return .atom (← atomText s)
  | n+1, .arr xs => do
    return (← xs.toList.mapM (decode n)).foldr Draft.cons .nil
  | _+1, j@(.obj fs) => do
    if fs.size == 1 then return .string (← j.getObjValAs? String "string")
    unless fs.size == 2 do throw "expected a hole"
    let id ← j.getObjValAs? Nat "id"
    let sort ← sortOf (← j.getObjValAs? String "hole")
    return .hole ⟨id,sort⟩
  | _, _ => .error "invalid draft node"

mutual
  private def encode : Draft → Except String Json
    | .atom s => return .str s
    | .string s => return Json.mkObj [("string",.str s)]
    | .nil => return .arr #[]
    | .cons x xs => do return .arr (((← encode x) :: (← encodeList xs)).toArray)
    | .hole h => return Json.mkObj [("id",toJson h.id),
        ("hole",toJson (if h.sort = .expression then "expr" else "type"))]
    | _ => .error "expected a source tree before expansion"

  private def encodeList : Draft → Except String (List Json)
    | .nil => return []
    | .cons x xs => do return (← encode x) :: (← encodeList xs)
    | _ => .error "improper draft list"
end

structure EditRequest where
  snapshot : Snapshot
  change : Change
  goal : Goal
  fragment : Draft

def readSnapshot (budget : Nat) (request : Json) : Except String Snapshot := do
  return ⟨← request.getObjValAs? Nat "revision", ← request.getObjValAs? Nat "next_hole",
    ← decode budget (← request.getObjVal? "forms")⟩

def readRequest (budget : Nat) (request : Json) : Except String EditRequest := do
  let snapshot ← readSnapshot budget request
  let fragment ← decode budget (← request.getObjVal? "fragment")
  let id ← request.getObjValAs? Nat "id"
  let sort ← sortOf (← request.getObjValAs? String "sort")
  let kind ← match ← request.getObjValAs? String "operation" with
    | "give" => pure Change.give
    | "refine" => pure Change.refine
    | _ => throw "unknown edit operation"
  return ⟨snapshot,kind,⟨id,sort⟩,fragment⟩

def response (out : Snapshot) : Except String Json := do
  return Json.mkObj [("revision",toJson out.revision),("next_hole",toJson out.nextId),
    ("forms",← encode out.tree)]

def revise (budget : Nat) (request : Json) : Except String Json := do
  let s ← readSnapshot budget request
  let tree ← decode budget (← request.getObjVal? "replacement")
  let some t := revise? s tree | throw "invalid revision, retired ID or changed hole sort"
  response t

theorem accepted_revision (ok : revise budget request = .ok reply) :
    ∃ s tree t, readSnapshot budget request = .ok s ∧ response t = .ok reply ∧
      revise? s tree = some t ∧ t.Valid ∧ t.tree = tree ∧ t.revision = s.revision+1 ∧
      s.nextId ≤ t.nextId ∧ ∀ g ∈ goals t.tree, g.id < s.nextId → g ∈ goals s.tree := by
  unfold revise at ok
  cases hs : readSnapshot budget request with
  | error e => simp [hs,bind,Except.bind] at ok
  | ok s =>
    cases hr : request.getObjVal? "replacement" with
    | error e => simp [hs,hr,bind,Except.bind] at ok
    | ok j =>
      cases hd : decode budget j with
      | error e => simp [hs,hr,hd,bind,Except.bind] at ok
      | ok tree =>
        cases hc : revise? s tree with
        | none => simp [hs,hr,hd,hc,bind,Except.bind,throw] at ok
        | some t =>
          exact ⟨s,tree,t,rfl,by simpa [hs,hr,hd,hc,bind,Except.bind] using ok,hc,revised_snapshot hc⟩

def edit (budget : Nat) (request : Json) : Except String Json := do
  let r ← readRequest budget request
  let some out := change? r.snapshot r.change r.goal r.fragment
    | throw "invalid revision, selected hole or fresh child IDs"
  response out

/-- A successful response from the JSON endpoint is the encoding of the
    changed revision and has the same completion semantics for every choice. -/
theorem accepted_edit (ok : edit budget request = .ok reply) :
    ∃ r t, readRequest budget request = .ok r ∧ response t = .ok reply ∧
      t.Valid ∧ t.revision = r.snapshot.revision+1 ∧ r.snapshot.nextId ≤ t.nextId ∧
      (r.goal ∉ goals t.tree) ∧
      ∀ choice, elaborate choice t.tree =
        elaborate (composed choice r.goal r.fragment) r.snapshot.tree := by
  unfold edit at ok
  cases hr : readRequest budget request with
  | error msg => simp [hr,bind,Except.bind] at ok
  | ok r =>
    cases hc : change? r.snapshot r.change r.goal r.fragment with
    | none => simp [hr,hc,bind,Except.bind,throw] at ok
    | some t =>
      have encoded : response t = .ok reply := by simpa [hr,hc,bind,Except.bind] using ok
      obtain ⟨wf,rev,next⟩ := change_valid hc
      exact ⟨r,t,rfl,encoded,wf,rev,next,selected_retires hc,change_elaborates hc⟩

/- Canonical text transport for the expanded source. A whole draft is a list
    of forms. Each top-level form ends in a newline, matching the source map. -/
mutual
  def rawText : Raw → Except String String
    | .atom s => atomText s
    | .string s => .ok (Risp.Strings.encode s)
    | .nil => .ok "()"
    | .cons a b => do
      let parts := (← rawText a) :: (← rawParts b)
      return "(" ++ String.intercalate " " parts ++ ")"
  def rawParts : Raw → Except String (List String)
    | .nil => .ok []
    | .cons a b => do return (← rawText a) :: (← rawParts b)
    | .atom _ | .string _ => .error "improper list in source"
end

def programText (root : Raw) : Except String String := do
  let forms ← rawParts root
  return String.join (forms.map (· ++ "\n"))

def preparationInput (t : Draft) := prepareDraft programText t

theorem closed_text (closed : goals t = []) (choice : Goal → Raw) :
    preparationInput t = .checked (programText (elaborate choice t)) :=
  closed_uses_kernel programText t closed choice

theorem open_text (openGoals : goals t ≠ []) :
    preparationInput t = .incomplete (goals t) :=
  open_before_preparation programText t openGoals

def sourceText (budget : Nat) (forms : Json) : Except String Json := do
  let t ← decode budget forms
  match preparationInput t with
  | .incomplete _ => throw "source contains an open hole"
  | .checked text => return .str (← text)

theorem sourceText_sound (ok : sourceText budget forms = .ok result) :
    ∃ t s, decode budget forms = .ok t ∧ goals t = [] ∧ result = .str s ∧
      ∀ choice, programText (elaborate choice t) = .ok s := by
  unfold sourceText at ok
  cases h : decode budget forms with
  | error m => simp [h,bind,Except.bind] at ok
  | ok t =>
    by_cases closed : goals t = []
    · have text := closed_text closed (fun _ => .nil)
      cases v : programText (elaborate (fun _ => .nil) t) with
      | error m => simp [h,text,v,bind,Except.bind] at ok
      | ok s =>
        have resultEq : result = Json.str s := by simpa [h,text,v,pure,Except.pure,bind,Except.bind] using ok.symm
        refine ⟨t,s,rfl,closed,resultEq,?_⟩
        intro choice
        rw [closed_choice_independent t closed choice (fun _ => .nil)]
        exact v
    · simp [h,open_text closed,bind,Except.bind,throw] at ok

/-- The caller supplies a kernel outcome for each inspected joint substitution
    in Cartesian order. Recompute witnesses, coverage and inconclusive cases. -/
def classification (_budget : Nat) (request : Json) : Except String Json := do
  let before ← request.getObjValAs? (List Nat) "before"
  let choices ← request.getObjValAs? (Array String) "choices"
  let after ← request.getObjValAs? (List Nat) "after"
  let probes ← request.getObjValAs? (List (Option Bool)) "probes"
  let witnesses ← request.getObjValAs? (List String) "witnesses"
  let size := before.prod * choices.size * after.prod
  if probes.length > size then throw "too many candidate observations"
  let key := Search.projected choices after.prod
  if (Search.answersFrom key 0 probes).eraseDups != witnesses then
    throw "witness keys disagree with checked candidate indices"
  return .str (match Search.report size key probes with
    | .unknown => "Unknown" | .impossible => "Impossible"
    | .unique _ => "Unique" | .multiple .. => "Multiple")

#print axioms accepted_atom
#print axioms accepted_revision
#print axioms closed_text
#print axioms open_text
#print axioms sourceText_sound
#print axioms accepted_edit
end Risp.Editor.Wire
