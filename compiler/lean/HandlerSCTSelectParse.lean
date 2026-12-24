import HandlerSCTSelectEncoding

/-!
A linear-time transducer from the wire SAT encoding to a nested list
of framed strings. Stack 0 contains the unread input, stack 1 collects
the reversed output, and stack 2 counts remaining literals in a clause.
The outer list ends when input is exhausted. The machine retains the
literal sign in its finite control while scanning the variable index.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Parse
open SingleTime SingleSAT SelectBits

def number (n : Nat) : Bits := List.replicate n true
def literal (l : Lit) : Bits := frame (number l.1) [l.2]
def clause (c : List Lit) : Bits := pack (c.map literal)
def formula (f : CNF) : Bits := pack (f.map clause)

/- Three frames surround each unary digit. The final ten bits encode
the number terminator, sign and literal terminator at their own depths. -/
private def digit : Bits := List.replicate 8 true
private def lastBits (b : Bool) : Bits :=
  [true,true,true,false,true,true,true,b,true,false]

private def piece : Nat → Bool → Bits
  | 0,b => lastBits b
  | n+1,b => digit ++ piece n b

private theorem piece_eq (n : Nat) (b : Bool) (s r : Bits) :
    frame (frame (literal (n,b)) s) r = piece n b ++ frame s r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change digit ++ frame (frame (literal (n,b)) s) r = _
    rw [ih,piece,List.append_assoc]

private theorem piece_length (n : Nat) (b : Bool) :
    (piece n b).length = 8*n + 10 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [piece,List.length_append,ih,show digit.length = 8 from rfl]
    omega

private def fragments : List Lit → Bits
  | [] => []
  | l::ls => piece l.1 l.2 ++ fragments ls

private theorem clause_eq (c : List Lit) (r : Bits) :
    frame (clause c) r = fragments c ++ false :: r := by
  induction c with
  | nil => rfl
  | cons l ls ih =>
    obtain ⟨n,b⟩ := l
    change frame (frame (literal (n,b)) (clause ls)) r = _
    rw [piece_eq,ih,fragments,List.append_assoc]

private def state (x y : Bits) (n : Nat) : Stacks
  | 0 => x
  | 1 => y
  | 2 => number n
  | _ => []

private theorem init (s : Bits) : SingleTime.start s = state s [] 0 := by
  funext i
  match i with
  | 0 | 1 | 2 | _+3 => rfl

variable {x y : Bits} {n : Nat}
private theorem pop0 (b : Bool) :
    Exec (.pop 0) (state (b::x) y n) (state x y n) 1 := by
  have e := Exec.pop (i := 0) (m := state (b::x) y n)
  rw [show put (state (b::x) y n) 0 ((state (b::x) y n) 0).tail = state x y n by
    funext i
    match i with
    | 0 | 1 | 2 | _+3 => rfl] at e
  exact e

private theorem push0 (b : Bool) :
    Exec (.push 0 b) (state x y n) (state (b::x) y n) 1 := by
  have e := Exec.push (i := 0) (b := b) (m := state x y n)
  rw [show put (state x y n) 0 (b :: (state x y n) 0) = state (b::x) y n by
    funext i
    match i with
    | 0 | 1 | 2 | _+3 => rfl] at e
  exact e

private theorem pop1 (b : Bool) :
    Exec (.pop 1) (state x (b::y) n) (state x y n) 1 := by
  have e := Exec.pop (i := 1) (m := state x (b::y) n)
  rw [show put (state x (b::y) n) 1 ((state x (b::y) n) 1).tail = state x y n by
    funext i
    match i with
    | 0 | 1 | 2 | _+3 => rfl] at e
  exact e

private theorem push1 (b : Bool) :
    Exec (.push 1 b) (state x y n) (state x (b::y) n) 1 := by
  have e := Exec.push (i := 1) (b := b) (m := state x y n)
  rw [show put (state x y n) 1 (b :: (state x y n) 1) = state x (b::y) n by
    funext i
    match i with
    | 0 | 1 | 2 | _+3 => rfl] at e
  exact e

private theorem pop2 : Exec (.pop 2) (state x y (n+1)) (state x y n) 1 := by
  have e := Exec.pop (i := 2) (m := state x y (n+1))
  rw [show put (state x y (n+1)) 2 ((state x y (n+1)) 2).tail = state x y n by
    funext i
    match i with
    | 0 | 1 | 2 | _+3 => rfl] at e
  exact e

private theorem push2 : Exec (.push 2 true) (state x y n) (state x y (n+1)) 1 := by
  have e := Exec.push (i := 2) (b := true) (m := state x y n)
  rw [show put (state x y n) 2 (true :: (state x y n) 2) = state x y (n+1) by
    funext i
    match i with
    | 0 | 1 | 2 | _+3 => rfl] at e
  exact e

private def emit : Bits → Code
  | [] => .skip
  | b::s => .seq (.push 1 b) (emit s)

private theorem emit_run (s : Bits) :
    Exec (emit s) (state x y n) (state x (s.reverse ++ y) n) (2*s.length+1) := by
  induction s generalizing y with
  | nil => exact .skip
  | cons b bs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 2*(bs.length+1)+1 = 1+(2*bs.length+1)+1 by omega]
    exact .seq (push1 b) ih

private theorem again {i : Nat} {z : Option Bool} {a b c : Stacks} {p q : Code}
    {t u : Nat} (more : (a i).head? ≠ z) (one : Exec p a b t)
    (rest : Exec (.seq (.loop i z p) q) b c u) :
    Exec (.seq (.loop i z p) q) a c (t+u+1) := by
  cases rest with
  | @seq _ _ _ v _ _ w loop finish =>
    rw [show t+(v+w+1)+1 = t+v+1+w+1 by omega]
    exact .seq (.more more one loop) finish

private def digits (b : Bool) : Code :=
  .seq (.loop 0 (some false) (.seq (.pop 0) (emit digit)))
    (.seq (.pop 0) (emit (lastBits b)))

private theorem digits_run (b : Bool) (j : Nat) :
    Exec (digits b) (state (num j x) y n) (state x ((piece j b).reverse ++ y) n)
      (20*j+25) := by
  induction j generalizing y with
  | zero => exact .seq (.stop rfl) (.seq (pop0 false) (emit_run (lastBits b)))
  | succ j ih =>
    rw [piece,List.reverse_append,List.append_assoc,
      show 20*(j+1)+25 = (1+(2*digit.length+1)+1)+(20*j+25)+1 by
        rw [show digit.length = 8 from rfl]; omega]
    exact again (by simp [state,num,List.replicate_succ])
      (.seq (pop0 true) (emit_run digit)) ih

private def readOne (b : Bool) : Code := .seq (.pop 0) (.seq (digits b) (.pop 2))
private def readLit : Code := .branch 0 (some true) (readOne true) (readOne false)

private theorem one_run (b : Bool) (j : Nat) :
    Exec (readOne b) (state (lit (j,b) x) y (n+1))
      (state x ((piece j b).reverse ++ y) n) (20*j+29) := by
  rw [show 20*j+29 = 1+((20*j+25)+1+1)+1 by omega]
  have d := digits_run (x := x) (y := y) (n := n+1) b j
  have r := Exec.seq d (pop2 (n := n))
  exact Exec.seq (pop0 b) r

private theorem literal_run (l : Lit) :
    Exec readLit (state (lit l x) y (n+1))
      (state x ((piece l.1 l.2).reverse ++ y) n) (20*l.1+30) := by
  obtain ⟨j,b⟩ := l
  cases b
  · exact .no (by simp [state,lit]) (one_run false j)
  · exact .yes rfl (one_run true j)

private def body : Code := .loop 2 none readLit

private theorem body_run (c : List Lit) :
    ∃ t, Exec body (state (c.foldr lit x) y c.length)
          (state x ((fragments c).reverse ++ y) 0) t ∧
      t + 20*x.length ≤ 20*(c.foldr lit x).length + 1 ∧
      (fragments c).length + 8*x.length ≤ 8*(c.foldr lit x).length := by
  induction c generalizing y with
  | nil => exact ⟨1,.stop rfl,by simp [Nat.add_comm],by simp [fragments]⟩
  | cons l ls ih =>
    obtain ⟨t,e,cost,len⟩ := ih (y := (piece l.1 l.2).reverse ++ y)
    rw [fragments,List.reverse_append,List.append_assoc,List.foldr_cons,List.length_cons]
    refine ⟨_,.more (by simp [state,number,List.replicate_succ]) (literal_run l) e,?_⟩
    rw [List.length_append,piece_length,lit,List.length_cons,num_length]
    omega

private def tally : Code := .loop 0 (some false) (.seq (.pop 0) (.push 2 true))

private theorem tally_run (j : Nat) :
    Exec tally (state (num j x) y n) (state (false::x) y (j+n)) (4*j+1) := by
  induction j generalizing n with
  | zero => rw [Nat.zero_add]; exact .stop rfl
  | succ j ih =>
    rw [show j+1+n = j+(n+1) by omega,show 4*(j+1)+1 = (1+1+1)+(4*j+1)+1 by omega]
    exact .more (by simp [state,num,List.replicate_succ]) (.seq (pop0 true) push2) ih

private def readClause : Code := .seq tally (.seq (.pop 0) (.seq body (.push 1 false)))

private theorem clause_run (c : List Lit) :
    ∃ t, Exec readClause (state (table lit c x) y 0)
          (state x (false :: ((fragments c).reverse ++ y)) 0) t ∧
      t + 20*x.length ≤ 20*(table lit c x).length ∧
      (fragments c).length + 1 + 8*x.length ≤ 8*(table lit c x).length := by
  obtain ⟨t,e,cost,len⟩ := body_run (x := x) (y := y) c
  have run := Exec.seq (tally_run (x := c.foldr lit x) (y := y) (n := 0) c.length)
    (Exec.seq (pop0 false) (Exec.seq e (push1 false)))
  refine ⟨_,run,?_⟩
  rw [table,num_length]
  omega

private def rows : Code := .loop 0 none readClause

private theorem rows_run (f : CNF) :
    ∃ t, Exec rows (state (f.foldr (table lit) []) y 0)
          (state [] ((formula f).reverse ++ y) 0) t ∧
      t ≤ 20*(f.foldr (table lit) []).length + f.length + 1 ∧
      (formula f).length ≤ 8*(f.foldr (table lit) []).length := by
  induction f generalizing y with
  | nil => exact ⟨1,.stop rfl,by decide,by decide⟩
  | cons c f ih =>
    obtain ⟨t,e,cost,len⟩ := clause_run (x := f.foldr (table lit) []) (y := y) c
    obtain ⟨u,r,charge,small⟩ := ih (y := false :: ((fragments c).reverse ++ y))
    have eq : formula (c::f) = fragments c ++ false :: formula f := clause_eq c (formula f)
    rw [eq,List.reverse_append,List.reverse_cons,List.append_assoc,List.append_assoc,
      List.singleton_append,List.foldr_cons]
    have more : ((state (table lit c (f.foldr (table lit) [])) y 0) 0).head? ≠ none := by
      unfold table
      cases c <;> simp [state,num,List.replicate_succ]
    refine ⟨_,.more more e r,?_⟩
    rw [List.length_append,List.length_cons,List.length_cons]
    omega

private def dropCount : Code := .seq (.loop 0 (some false) (.pop 0)) (.pop 0)

private theorem drop_run (j : Nat) :
    Exec dropCount (state (num j x) y 0) (state x y 0) (2*j+3) := by
  induction j with
  | zero => exact .seq (.stop rfl) (pop0 false)
  | succ j ih =>
    rw [show 2*(j+1)+3 = 1+(2*j+3)+1 by omega]
    exact again (by simp [state,num,List.replicate_succ]) (pop0 true) ih

private def move (b : Bool) : Code := .seq (.pop 1) (.push 0 b)
private def rewind : Code := .loop 1 none (.branch 1 (some true) (move true) (move false))

private theorem rewind_run (s : Bits) :
    Exec rewind (state x s 0) (state (s.reverse ++ x) [] 0) (5*s.length+1) := by
  induction s generalizing x with
  | nil => exact .stop rfl
  | cons b bs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,
      show 5*(bs.length+1)+1 = 4+(5*bs.length+1)+1 by omega]
    cases b
    · exact .more (by simp [state]) (.no (by simp [state]) (.seq (pop1 false) (push0 false))) ih
    · exact .more (by simp [state]) (.yes rfl (.seq (pop1 true) (push0 true))) ih

def program : Code := .seq dropCount (.seq rows rewind)

theorem formula_length (f : CNF) : (formula f).length ≤ 8*(sat f).length := by
  obtain ⟨_,_,_,len⟩ := rows_run (y := []) f
  rw [sat,table,num_length]
  omega

theorem program_run (f : CNF) :
    ∃ t, Run program (sat f) (formula f) t ∧ t ≤ 60*(sat f).length := by
  obtain ⟨t,r,cost,len⟩ := rows_run (y := []) f
  rw [List.append_nil] at r
  have w := rewind_run (x := []) (formula f).reverse
  rw [List.reverse_reverse,List.append_nil,List.length_reverse] at w
  have h := Exec.seq (drop_run (x := f.foldr (table lit) []) (y := []) f.length)
    (Exec.seq r w)
  simp only [Run,init]
  refine ⟨_,h,?_⟩
  rw [sat,table,num_length]
  omega

theorem parse : ∃ program : Code, ∃ p : Poly, ∀ f : CNF,
    ∃ t, Run program (sat f) (formula f) t ∧ t ≤ p.atN (sat f).length :=
  ⟨program,.mul (.num 60) .arg,program_run⟩

#print axioms parse
#print axioms formula_length
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Parse
