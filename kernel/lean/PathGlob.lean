import Std

/-! Case-sensitive relative glob patterns. The specification consumes Unicode
scalar values within components, and entire visible components for **. -/
namespace Risp.PathGlob

inductive Token where
  | literal (c : Char) | anyChar | star | cls (negated : Bool) (ranges : List (Char × Char))
  deriving Repr, BEq

inductive Segment where
  | recursive | name (tokens : List Token)
  deriving Repr, BEq

private def ranges : List Char → Except String (List (Char × Char))
  | lo :: '-' :: hi :: rest => do
    if hi < lo then throw "reversed glob character range"
    return (lo,hi) :: (← ranges rest)
  | c :: rest => return (c,c) :: (← ranges rest)
  | [] => return []

private def readClass (cs : List Char) : Except String (Token × List Char) := do
  let negated := cs.head? == some '!'
  let first :: rest := if negated then cs.drop 1 else cs
    | throw "unterminated glob character class"
  let ']' :: after := rest.dropWhile (· != ']') | throw "unterminated glob character class"
  return (.cls negated (← ranges (first :: rest.takeWhile (· != ']'))), after)

private def tokens : Nat → List Char → Except String (List Token)
  | _, [] => return []
  | 0, _ :: _ => throw "unterminated glob character class"
  | fuel+1, c::cs => do
    if c == '[' then
      let (t, rest) ← readClass cs
      return t :: (← tokens fuel rest)
    let t := if c == '*' then .star else if c == '?' then .anyChar else .literal c
    return t :: (← tokens fuel cs)

def compile (pattern : String) : Except String (List Segment) := do
  if pattern.contains (Char.ofNat 0) then throw "NUL in glob pattern"
  let mut segments := []
  for part in pattern.splitOn "/" do
    if part == "" || part == ".." then
      throw "glob needs a relative pattern with nonempty components and no '..'"
    if part != "." then
      let t ← if part == "**" then pure .recursive else do
        let cs := part.toList
        pure (Segment.name (← tokens cs.length cs))
      segments := t :: segments
  if segments.isEmpty then throw "glob pattern must name an entry"
  return segments.reverse

/-- Suffixes reachable by consuming zero or more admissible elements. -/
private def skips (accept : α → Bool) : List α → List (List α)
  | [] => [[]]
  | x :: xs => (x :: xs) :: (if accept x then skips accept xs else [])

private def tokenStep (t : Token) (cs : List Char) : List (List Char) :=
  match t, cs with
  | .star, _ => skips (fun _ => true) cs
  | .anyChar, _ :: rest => [rest]
  | .literal c, x :: rest => if c == x then [rest] else []
  | .cls neg rs, x :: rest =>
    if rs.any (fun (lo,hi) => lo ≤ x && x ≤ hi) != neg then [rest] else []
  | _, [] => []

private def nameMatches (ts : List Token) (s : String) : Bool :=
  (!s.startsWith "." || ts.head? == some (.literal '.')) &&
    (ts.foldl (fun possible t => (possible.flatMap (tokenStep t)).eraseDups) [s.toList]).contains []

private def segmentStep : Segment → List String → List (List String)
  | .recursive, xs => skips (fun s => !s.startsWith ".") xs
  | .name ts, s :: rest => if nameMatches ts s then [rest] else []
  | .name _, [] => []

def «matches» (pattern : List Segment) (relative : String) : Bool :=
  let parts := relative.splitOn "/"
  parts.all (fun s => s != "" && s != "." && s != "..") &&
    (pattern.foldl (fun possible t => (possible.flatMap (segmentStep t)).eraseDups) [parts]).contains []

def select (pattern : String) (candidates : List String) : Except String (List String) := do
  let p ← compile pattern
  return ((candidates.filter («matches» p)).eraseDups).mergeSort

/-- Selection includes exactly the matching entries in the candidate inventory. -/
theorem mem_select (pat : String) (p : List Segment) (xs ys : List String) (s : String)
    (parsed : compile pat = .ok p) (result : select pat xs = .ok ys) :
    s ∈ ys ↔ s ∈ xs ∧ «matches» p s = true := by
  simp [select, parsed, bind, Except.bind, pure, Except.pure] at result
  subst ys
  simp [List.mem_eraseDups]

end Risp.PathGlob
