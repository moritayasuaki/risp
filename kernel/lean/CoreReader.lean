import Std

namespace Risp.LastUse.Front

inductive Tree where
  | atom (name : String) (offset : Nat)
  | num (word : UInt32) (offset : Nat) (spelling : String)
  | seq (children : List Tree) (offset : Nat)
  deriving Repr, Inhabited

def identifier (s : String) : Bool :=
  match s.toList with
  | [] => false
  | c :: cs => (c.isAlpha || c == '_') &&
       cs.all (fun x => x.isAlphanum || x == '_' || x == '-') ||
       ["bool->datum", "u32->datum", "symbol->datum"].contains s

def validSymbol (s : String) : Bool := s.toList.all (·.toNat < 128) && identifier s

def tokenize (source : String) : List (Nat × String) := Id.run do
  let mut tokens := #[]
  let mut atom := ""
  let mut comment := false
  let mut pos := 0
  let mut start := 0
  for c in source.toList do
    if comment then
      if c == '\n' then comment := false
    else if [' ', '\t', '\r', '\n', ';', '(', ')'].contains c then
      if !atom.isEmpty then
        tokens := tokens.push (start,atom)
        atom := ""
      if c == ';' then comment := true
      if c == '(' || c == ')' then tokens := tokens.push (pos,String.singleton c)
    else
      if atom.isEmpty then start := pos
      atom := atom.push c
    pos := pos + 1
  if !atom.isEmpty then tokens := tokens.push (start,atom)
  return tokens.toList

def numeral (s : String) : Option Nat := do
  let digits := s.toList
  guard (!digits.isEmpty)
  digits.foldlM (fun value c => do
    guard ('0' ≤ c && c ≤ '9')
    return 10 * value + (c.toNat - '0'.toNat)) 0

def readTrees (source : String) : Except String (List Tree) := do
  let mut stack : List (Nat × List Tree) := []
  let mut current := []
  for (pos,token) in tokenize source do
    if token == "(" then
      stack := (pos,current) :: stack
      current := []
    else if token == ")" then
      match stack with
      | [] => throw "ReadError: unexpected close parenthesis"
      | (start,parent) :: outer =>
        current := .seq current.reverse start :: parent
        stack := outer
    else if identifier token || token == "#t" || token == "#f" then
      current := .atom token pos :: current
    else if let some n := numeral token then
      if n ≥ 2^32 then throw "ReadError: numeral exceeds U32"
      current := .num n.toUInt32 pos token :: current
    else throw s!"ReadError: invalid token {token}"
  if !stack.isEmpty then throw "ReadError: missing close parenthesis"
  return current.reverse

def validBinder (name : String) : Bool :=
  let reserved := ["def", "view", "Unit", "Bool", "U32", "Symbol", "Datum", "Copy", "Pair", "Fn", "mut", "ref", "ref-mut", "project", "field", "if", "begin", "let", "let-mut", "borrow", "assign-root", "replace-place", "write-ref", "touch", "drop", "shared", "unique", "via", "share", "reborrow", "unit", "symbol", "quote", "pair", "cons", "add", "is-zero", "symbol-equal", "lambda", "invoke", "load", "fn-val", "inst", "match-datum", "match-ref", "nil", "bool", "num", "sym", "bool->datum", "u32->datum", "symbol->datum"]
  identifier name && !reserved.contains name

def readBytes (source : ByteArray) : Except String (List Tree) := do
  unless source.data.all (· < 128) do throw "ReadError: source must be ASCII"
  let some ascii := String.fromUTF8? source | throw "ReadError: invalid encoding"
  readTrees ascii

end Risp.LastUse.Front
