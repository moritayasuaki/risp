import CoreReader
import StringLiterals

/-! Reader for the UTF-8 host fragment. Offsets are byte positions in the
original file, including comments and the original spelling of escapes. -/
namespace Risp.IOReader

inductive Tree where
  | atom (name : String) (atByte : Nat)
  | text (value : String) (atByte : Nat)
  | group (children : List Tree) (atByte : Nat)
  deriving Repr, Inhabited

private inductive Token where
  | start | stop | atom (s : String) | text (s : String)

private def space (c : Char) := [' ', '\n', '\r', '\t'].contains c
private def wordChar (c : Char) := !space c && !['(', ')', ';', '"'].contains c

/-- Decimal i64 payloads accept one optional sign and the full signed range. -/
def signedDecimal (s : String) : Option Int64 := do
  let (negative,digits) := match s.toList with
    | '-'::rest => (true,rest)
    | '+'::rest => (false,rest)
    | chars => (false,chars)
  let n ← LastUse.Front.numeral (String.ofList digits)
  guard (if negative then n ≤ 2^63 else n < 2^63)
  return Int64.ofInt (if negative then -Int.ofNat n else Int.ofNat n)

/-- A source integer is signed if it has an explicit sign or i64 suffix. -/
def signedLiteral (s : String) : Option Int64 := do
  if s.endsWith "i64" then return ← signedDecimal (s.dropEnd 3).toString
  guard (s.startsWith "-" || s.startsWith "+")
  signedDecimal s

private def lex (portable : Bool) (extraAtom : String → Bool) :
    Nat → List Char → Nat → Except String (List (Nat × Token))
  | _, [], _ => pure []
  | 0, _::_, _ => throw "reader fuel exhausted"
  | fuel+1, c::cs, pos => do
    if space c then return ← lex portable extraAtom fuel cs (pos+1)
    if c == ';' then
      let comment := cs.takeWhile (· != '\n')
      unless comment.all (·.toNat < 128) do throw "non-ASCII comment"
      return ← lex portable extraAtom fuel (cs.drop comment.length) (pos+1+comment.length)
    let token ← match c with
      | '(' => pure (.start,cs,pos+1)
      | ')' => pure (.stop,cs,pos+1)
      | '"' => do
        let some (s,tail) := Risp.Strings.decodePrefix (c::cs) | throw "invalid string literal"
        let spelling := (c::cs).take (cs.length+1-tail.length)
        pure (.text s,tail,pos+(String.ofList spelling).utf8ByteSize)
      | _ => do
        let word := c :: cs.takeWhile wordChar
        let s := String.ofList word
        unless word.all (·.toNat < 128) &&
          (Risp.LastUse.Front.identifier s || s == "#t" || s == "#f" ||
            (Risp.LastUse.Front.numeral s).any (· < 2^32) || (signedLiteral s).isSome ||
            (portable && (signedDecimal s).isSome) || extraAtom s) do throw s!"invalid atom {s}"
        pure (.atom s,cs.drop (word.length-1),pos+word.length)
    let (value,tail,offset) := token
    return (pos,value) :: (← lex portable extraAtom fuel tail offset)

def readStringWith (src : String) (sourceFile : Bool) (extraAtom : String → Bool) :
    Except String (List Tree) := do
  let all := src.toList
  -- The script loader ignores a leading shebang. Keep subsequent byte sites,
  -- including when the interpreter path itself contains non-ASCII characters.
  let (chars,start) := match sourceFile, all with
    | true, '#' :: '!' :: _ =>
      let first := all.takeWhile (· != '\n')
      (all.drop first.length, (String.ofList first).utf8ByteSize)
    | _, _ => (all,0)
  let tokens ← lex (!sourceFile) extraAtom chars.length chars start
  let mut stack : List (Nat × List Tree) := []
  let mut current := []
  for (off,token) in tokens do
    match token with
    | .atom s => current := .atom s off :: current
    | .text s => current := .text s off :: current
    | .start =>
      unless stack.length < 256 do throw "source nesting limit"
      stack := (off,current)::stack
      current := []
    | .stop =>
      let (start,parent)::outer := stack | throw "unexpected closing parenthesis"
      stack := outer
      current := .group current.reverse start :: parent
  unless stack.isEmpty do throw "unclosed list"
  return current.reverse

def readString (src : String) (sourceFile := false) : Except String (List Tree) :=
  readStringWith src sourceFile (fun _ => false)

def read (bytes : ByteArray) : Except String (List Tree) := do
  let some src := String.fromUTF8? bytes | throw "invalid UTF-8"
  readString src true

/-- Reading the bytes of a known source string uses exactly its original characters. -/
theorem read_toUTF8 (s : String) : read s.toUTF8 = readString s true := by
  cases s with
  | ofByteArray b valid => simp [read, String.fromUTF8?, String.toUTF8, String.fromUTF8, valid]

end Risp.IOReader
