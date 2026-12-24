import HandlerSCTSelectFlag

/-!
Linear-time implementation of the SAT marker transformation on bit
stacks. Stack zero holds the unread input. Stack one collects the
reversed output, stack two holds the pending second copy of a clause
and stack three is the literal counter or a reversal buffer.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.SelectFlag
open SingleTime SingleSAT SelectBits

namespace BoostMachine

def regs (x y z c : Bits) : Stacks
  | 0 => x
  | 1 => y
  | 2 => z
  | 3 => c
  | _ => []

private theorem init (x : Bits) : SingleTime.start x = regs x [] [] [] := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | _+4 => rfl

variable {x y z c : Bits} {b : Bool}

private theorem put0 (s : Bits) :
    put (regs x y z c) 0 s = regs s y z c := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | _+4 => rfl

private theorem push0 (b : Bool) :
    Exec (.push 0 b) (regs x y z c) (regs (b::x) y z c) 1 := by
  have h := Exec.push (m := regs x y z c) (i := 0) (b := b)
  rw [put0] at h
  exact h

private theorem pop0 (b : Bool) :
    Exec (.pop 0) (regs (b::x) y z c) (regs x y z c) 1 := by
  have h := Exec.pop (m := regs (b::x) y z c) (i := 0)
  rw [put0] at h
  exact h

private theorem put1 (s : Bits) :
    put (regs x y z c) 1 s = regs x s z c := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | _+4 => rfl

private theorem push1 (b : Bool) :
    Exec (.push 1 b) (regs x y z c) (regs x (b::y) z c) 1 := by
  have h := Exec.push (m := regs x y z c) (i := 1) (b := b)
  rw [put1] at h
  exact h

private theorem pop1 (b : Bool) :
    Exec (.pop 1) (regs x (b::y) z c) (regs x y z c) 1 := by
  have h := Exec.pop (m := regs x (b::y) z c) (i := 1)
  rw [put1] at h
  exact h

private theorem put2 (s : Bits) :
    put (regs x y z c) 2 s = regs x y s c := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | _+4 => rfl

private theorem push2 (b : Bool) :
    Exec (.push 2 b) (regs x y z c) (regs x y (b::z) c) 1 := by
  have h := Exec.push (m := regs x y z c) (i := 2) (b := b)
  rw [put2] at h
  exact h

private theorem pop2 (b : Bool) :
    Exec (.pop 2) (regs x y (b::z) c) (regs x y z c) 1 := by
  have h := Exec.pop (m := regs x y (b::z) c) (i := 2)
  rw [put2] at h
  exact h

private theorem put3 (s : Bits) :
    put (regs x y z c) 3 s = regs x y z s := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | _+4 => rfl

private theorem push3 (b : Bool) :
    Exec (.push 3 b) (regs x y z c) (regs x y z (b::c)) 1 := by
  have h := Exec.push (m := regs x y z c) (i := 3) (b := b)
  rw [put3] at h
  exact h

private theorem pop3 (b : Bool) :
    Exec (.pop 3) (regs x y z (b::c)) (regs x y z c) 1 := by
  have h := Exec.pop (m := regs x y z (b::c)) (i := 3)
  rw [put3] at h
  exact h

private def write (i : Nat) : Bits → Code
  | [] => .skip
  | b::bs => .seq (.push i b) (write i bs)

private theorem write1 (s : Bits) :
    Exec (write 1 s) (regs x y z c) (regs x (s.reverse ++ y) z c) (2*s.length+1) := by
  induction s generalizing y with
  | nil => exact .skip
  | cons b bs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.mul_succ,
      show 2*bs.length+2+1 = 1+(2*bs.length+1)+1 by omega]
    exact .seq (push1 b) ih

private theorem write2 (s : Bits) :
    Exec (write 2 s) (regs x y z c) (regs x y (s.reverse ++ z) c) (2*s.length+1) := by
  induction s generalizing z with
  | nil => exact .skip
  | cons b bs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.mul_succ,
      show 2*bs.length+2+1 = 1+(2*bs.length+1)+1 by omega]
    exact .seq (push2 b) ih

private def both (b : Bool) := Code.seq (.pop 0) (.seq (.push 1 b) (.push 2 b))

private theorem both_run (b : Bool) :
    Exec (both b) (regs (b::x) y z c) (regs x (b::y) (b::z) c) 5 :=
  .seq (pop0 b) (.seq (push1 b) (push2 b))

private def digits := Code.loop 0 (some false) (both true)

private theorem digits_run (n : Nat) :
    Exec digits (regs (num n x) y z c) (regs (false::x)
      (List.replicate n true ++ y) (List.replicate n true ++ z) c) (6*n+1) := by
  induction n generalizing y z with
  | zero => exact .stop rfl
  | succ n ih =>
    rw [show num (n+1) x = true :: num n x by simp [num,List.replicate_succ],
      List.replicate_succ',List.append_assoc,List.append_assoc,List.singleton_append,
      List.singleton_append,Nat.mul_succ,show 6*n+6+1 = 5+(6*n+1)+1 by omega]
    exact .more (by simp [regs]) (both_run true) ih


private def sign := Code.branch 0 (some true) (both true) (both false)

private theorem sign_run (b : Bool) :
    Exec sign (regs (b::x) y z c) (regs x (b::y) (b::z) c) 6 := by
  cases b
  · exact .no (by simp [regs]) (both_run false)
  exact .yes rfl (both_run true)

private def literal := Code.seq sign
  (.seq (.seq (.push 1 true) (.push 2 true)) (.seq digits (.seq (both false) (.pop 3))))

private theorem literal_run (l : Lit) :
    Exec literal (regs (lit l x) y z (true::c))
      (regs x ((lit (shifted l) []).reverse ++ y) ((lit (shifted l) []).reverse ++ z) c)
      (6*l.1+20) := by
  obtain ⟨i,b⟩ := l
  have h := Exec.seq (sign_run (x := num i x) (y := y) (z := z) (c := true::c) b)
    (Exec.seq (Exec.seq (push1 true) (push2 true)) (Exec.seq (digits_run i)
      (Exec.seq (both_run false) (pop3 true))))
  have e : (lit (shifted (i,b)) []).reverse = false :: List.replicate i true ++ [true,b] := by
    simp [lit,shifted,num,List.replicate_succ]
  rw [e,show 6*(i,b).1+20 = 6+(3+((6*i+1)+(5+1+1)+1)+1)+1 by simp; omega]
  simp only [List.cons_append,List.append_assoc,List.nil_append]
  exact h

private def body := Code.loop 3 none literal

private def literals (ls : List Lit) : Bits := ls.foldr lit []

private theorem fold_lits (ls : List Lit) (r : Bits) :
    ls.foldr lit r = literals ls ++ r := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [literals] at ih ⊢
    simp [lit,num] at ih ⊢
    exact ih

private theorem literals_cons (l : Lit) (ls : List Lit) :
    literals (l::ls) = lit l [] ++ literals ls := by
  simp [literals,lit,num]

private theorem shifted_length (ls : List Lit) :
    (literals (ls.map shifted)).length = (literals ls).length + ls.length := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [List.map_cons,literals_cons,literals_cons,List.length_append,List.length_append,ih]
    simp only [lit,shifted,List.length_cons,num_length]
    omega

private theorem body_run (ls : List Lit) :
    Exec body (regs (literals ls ++ x) y z (List.replicate ls.length true))
      (regs x ((literals (ls.map shifted)).reverse ++ y)
        ((literals (ls.map shifted)).reverse ++ z) [])
      (6*(literals ls).length + 9*ls.length + 1) := by
  induction ls generalizing y z with
  | nil => exact .stop rfl
  | cons l ls ih =>
    have e := literal_run (x := literals ls ++ x) (y := y) (z := z)
      (c := List.replicate ls.length true) l
    have le : lit l [] ++ literals ls ++ x = lit l (literals ls ++ x) := by simp [lit,num]
    have a : (lit l []).length = l.1 + 2 := by simp [lit,num]
    rw [List.map_cons,literals_cons,literals_cons,le,List.length_append,a,List.length_cons,
      List.replicate_succ,List.reverse_append,List.append_assoc,List.append_assoc]
    rw [show 6 * (l.1 + 2 + (literals ls).length) + 9*(ls.length+1)+1 =
      (6*l.1+20)+(6*(literals ls).length+9*ls.length+1)+1 by omega]
    exact .more (by simp [regs]) e ih

private def count := Code.loop 0 (some false) (.seq (both true) (.push 3 true))

private theorem count_run (n : Nat) :
    Exec count (regs (num n x) y z c)
      (regs (false::x) (List.replicate n true ++ y) (List.replicate n true ++ z)
        (List.replicate n true ++ c)) (8*n+1) := by
  induction n generalizing y z c with
  | zero => exact .stop rfl
  | succ n ih =>
    rw [show num (n+1) x = true :: num n x by simp [num,List.replicate_succ],
      List.replicate_succ',List.append_assoc,List.append_assoc,List.append_assoc,
      List.singleton_append,List.singleton_append,List.singleton_append,
      Nat.mul_succ,show 8*n+8+1 = 7+(8*n+1)+1 by omega]
    exact .more (by simp [regs]) (.seq (both_run true) (push3 true)) ih

private def moveBit (i j : Nat) (b : Bool) := Code.seq (.pop i) (.push j b)
private def reverse (i j : Nat) := Code.loop i none
  (.branch i (some true) (moveBit i j true) (moveBit i j false))

private theorem reverse2 (z : Bits) :
    Exec (reverse 2 3) (regs x y z c) (regs x y [] (z.reverse ++ c)) (5*z.length+1) := by
  induction z generalizing c with
  | nil => exact .stop rfl
  | cons b bs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.mul_succ,
      show 5*bs.length+5+1 = 4+(5*bs.length+1)+1 by omega]
    cases b
    · exact .more (by simp [regs]) (.no (by simp [regs]) (.seq (pop2 false) (push3 false))) ih
    exact .more (by simp [regs]) (.yes rfl (.seq (pop2 true) (push3 true))) ih

private theorem reverse3 (c : Bits) :
    Exec (reverse 3 1) (regs x y z c) (regs x (c.reverse ++ y) z []) (5*c.length+1) := by
  induction c generalizing y with
  | nil => exact .stop rfl
  | cons b bs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.mul_succ,
      show 5*bs.length+5+1 = 4+(5*bs.length+1)+1 by omega]
    cases b
    · exact .more (by simp [regs]) (.no (by simp [regs]) (.seq (pop3 false) (push1 false))) ih
    exact .more (by simp [regs]) (.yes rfl (.seq (pop3 true) (push1 true))) ih

private theorem reverse1 (y : Bits) :
    Exec (reverse 1 0) (regs x y z c) (regs (y.reverse ++ x) [] z c) (5*y.length+1) := by
  induction y generalizing x with
  | nil => exact .stop rfl
  | cons b bs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.mul_succ,
      show 5*bs.length+5+1 = 4+(5*bs.length+1)+1 by omega]
    cases b
    · exact .more (by simp [regs]) (.no (by simp [regs]) (.seq (pop1 false) (push0 false))) ih
    exact .more (by simp [regs]) (.yes rfl (.seq (pop1 true) (push0 true))) ih

private def appendSecond := Code.seq (reverse 2 3) (reverse 3 1)

private theorem append_run (s : Bits) :
    Exec appendSecond (regs x y s.reverse []) (regs x (s.reverse ++ y) [] [])
      (10*s.length+3) := by
  have h := (reverse2 (x := x) (y := y) (c := []) s.reverse)
  simp only [List.append_nil,List.reverse_reverse,List.length_reverse] at h
  rw [show 10*s.length+3 = (5*s.length+1)+(5*s.length+1)+1 by omega]
  exact Exec.seq h (reverse3 _)

private def firstBits : Bits := [true,false,true,false]
private def secondBits : Bits := [true,true,false,true,false,true,false]

private def front := Code.seq count (.seq (.pop 0) (.seq (write 1 firstBits) (write 2 secondBits)))

private theorem front_run (n : Nat) :
    Exec front (regs (num n x) y [] [])
      (regs x ((List.replicate n true ++ firstBits).reverse ++ y)
        (List.replicate n true ++ secondBits).reverse (List.replicate n true)) (8*n+29) := by
  have h := Exec.seq (count_run (x := x) (y := y) (z := []) (c := []) n)
    (Exec.seq (pop0 false) (Exec.seq (write1 firstBits) (write2 secondBits)))
  rw [show 8*n+29 = 8*n+1+(1+((2*firstBits.length+1)+(2*secondBits.length+1)+1)+1)+1 by
    simp [firstBits,secondBits]]
  simp only [List.reverse_append,List.reverse_replicate,List.append_assoc,List.append_nil] at h ⊢
  exact h

private def single (ls : List Lit) := table lit ls []
private def records (f : CNF) := f.foldr (table lit) []

private theorem record (ls : List Lit) (s : Bits) :
    table lit ls s = single ls ++ s := by
  rw [single,table,table,fold_lits,fold_lits]
  simp [num]

private theorem record_cons (ls : List Lit) (f : CNF) :
    records (ls::f) = single ls ++ records f := record ls _

private theorem single_length (ls : List Lit) :
    (single ls).length = ls.length + 1 + (literals ls).length := by
  rw [single,table,num_length];rfl

private def row (p : Bits) (ls : List Lit) : Bits :=
  (List.replicate ls.length true ++ p) ++ literals (ls.map shifted)

private theorem doubled (ls : List Lit) :
    records (duplicate ls) = row firstBits ls ++ row secondBits ls := by
  rw [duplicate,record_cons,record_cons,show records [] = [] by rfl,List.append_nil]
  have once :
      single (positive::ls.map shifted) = row firstBits ls := by
    simp only [single,table,List.length_cons,List.length_map,List.foldr_cons,row,num,
      List.replicate_succ',List.append_assoc]
    rfl
  have twice :
      single (positive::positive::ls.map shifted) = row secondBits ls := by
    simp only [single,table,List.length_cons,List.length_map,List.foldr_cons,row,num,
      List.replicate_succ',List.append_assoc]
    rfl
  rw [once,twice]

private def clause := Code.seq (.seq front body) appendSecond

private theorem clause_run (ls : List Lit) (x y : Bits) :
    ∃ t, Exec clause (regs (single ls ++ x) y [] [])
      (regs x ((records (duplicate ls)).reverse ++ y) [] []) t ∧
      t+1 ≤ 110*(single ls).length := by
  have start : single ls ++ x = num ls.length (literals ls ++ x) := by
    rw [← record,table,fold_lits]
  have a := front_run (x := literals ls ++ x) (y := y) ls.length
  have b := body_run (x := x) (y := (List.replicate ls.length true ++ firstBits).reverse ++ y)
    (z := (List.replicate ls.length true ++ secondBits).reverse) ls
  have h := Exec.seq a b
  rw [← List.append_assoc,← List.reverse_append,← List.reverse_append] at h
  have one := Exec.seq h (append_run (row secondBits ls))
  rw [start,doubled,List.reverse_append,List.append_assoc]
  refine ⟨_,one,?_⟩
  rw [single_length]
  simp only [row,List.length_append,List.length_replicate,shifted_length]
  rw [show secondBits.length = 7 by rfl]
  omega

private def allClauses := Code.loop 0 none clause

private theorem many (ls : List Lit) (f : CNF) :
    records ((ls::f).flatMap duplicate) =
      records (duplicate ls) ++ records (f.flatMap duplicate) := by
  rw [List.flatMap_cons]
  simp [duplicate,record_cons,show records [] = [] by rfl]

private theorem all_run (f : CNF) (y : Bits) :
    ∃ t, Exec allClauses (regs (records f) y [] [])
      (regs [] ((records (f.flatMap duplicate)).reverse ++ y) [] []) t ∧
      t ≤ 110*(records f).length+1 := by
  induction f generalizing y with
  | nil => exact ⟨1,.stop rfl,Nat.le_refl _⟩
  | cons ls f ih =>
    obtain ⟨u,h,le⟩ := clause_run ls (records f) y
    obtain ⟨t,r,cap⟩ := ih ((records (duplicate ls)).reverse ++ y)
    rw [record_cons,many,List.reverse_append,List.append_assoc]
    refine ⟨_,.more ?_ h r,?_⟩
    · change (single ls ++ records f).head? ≠ none
      have := single_length ls
      intro no
      have len := congrArg List.length (List.head?_eq_none_iff.mp no)
      rw [List.length_append,List.length_nil] at len
      omega
    rw [List.length_append]
    omega

private theorem doubles_size (f : CNF) :
    (records (f.flatMap duplicate)).length ≤ 11*(records f).length := by
  induction f with
  | nil => exact Nat.le_refl 0
  | cons ls f ih =>
    rw [many,doubled,record_cons]
    simp only [row,List.length_append,List.length_replicate,shifted_length,single_length]
    rw [show firstBits.length = 4 by rfl,show secondBits.length = 7 by rfl]
    omega

private def twice := Code.loop 0 (some false)
  (.seq (.pop 0) (.seq (.push 1 true) (.push 1 true)))

private theorem twice_run (n : Nat) :
    Exec twice (regs (num n x) y [] [])
      (regs (false::x) (List.replicate (2*n) true ++ y) [] []) (6*n+1) := by
  induction n generalizing y with
  | zero => exact .stop rfl
  | succ n ih =>
    rw [show num (n+1) x = true :: num n x by simp [num,List.replicate_succ],
      Nat.mul_succ,List.replicate_succ',List.replicate_succ',
      List.append_assoc,List.append_assoc,List.singleton_append,List.singleton_append,
      Nat.mul_succ,show 6*n+6+1 = 5+(6*n+1)+1 by omega]
    exact .more (by simp [regs]) (.seq (pop0 true) (.seq (push1 true) (push1 true))) ih

private def suffixBits : Bits := [true,false,true,false,false,false]
private def header (f : CNF) := List.replicate (2*f.length) true ++ suffixBits
private def beginFile := Code.seq twice (.seq (.pop 0) (write 1 suffixBits))

private theorem start_run (f : CNF) :
    Exec beginFile (SingleTime.start (sat f)) (regs (records f) (header f).reverse [] [])
      (6*f.length+17) := by
  have h := Exec.seq (twice_run (x := records f) (y := []) f.length)
    (Exec.seq (pop0 false) (write1 suffixBits))
  rw [init,header,List.reverse_append,List.reverse_replicate]
  rw [List.append_nil] at h
  exact h

private theorem sat_header (f : CNF) :
    sat (boost f) = header f ++ records (f.flatMap duplicate) := by
  change num (boost f).length (records (boost f)) = _
  rw [boost_length,boost,record_cons,num,header,List.replicate_succ',List.append_assoc,
    List.append_assoc]
  rfl

theorem output_bound (f : CNF) : (sat (boost f)).length ≤ 11*(sat f).length := by
  rw [sat_header,header,List.length_append,List.length_append,List.length_replicate,
    show suffixBits.length = 6 by rfl]
  have := doubles_size f
  change _ ≤ 11*(num f.length (records f)).length
  rw [num_length]
  omega

def code := Code.seq (.seq beginFile allClauses) (reverse 1 0)

theorem run (f : CNF) :
    ∃ t, Run code (sat f) (sat (boost f)) t ∧ t ≤ 165*(sat f).length := by
  obtain ⟨s,exec,le⟩ := all_run f (header f).reverse
  have h := Exec.seq (start_run f) exec
  rw [← List.reverse_append,← sat_header] at h
  have a := Exec.seq h (reverse1 (sat (boost f)).reverse)
  rw [List.reverse_reverse,List.append_nil,← init,List.length_reverse] at a
  refine ⟨_,a,?_⟩
  have cap := output_bound f
  have eq : (sat f).length = f.length + 1 + (records f).length := num_length _ _
  omega

end BoostMachine

private def once (c : List Lit) := positive :: c.map shifted
private def twice (c : List Lit) := positive :: once c

private theorem once_inj {c d : List Lit} (e : once c = once d) : c = d := by
  let undo := fun l : Lit => (l.1-1,l.2)
  have m := congrArg (List.map undo) (List.cons.inj e).2
  simpa [Function.comp_def,undo,shifted] using m

private theorem once_ne_twice (c d : List Lit) : once c ≠ twice d := by
  cases c with
  | nil => simp [once,twice]
  | cons x xs => simp [once,twice,positive,shifted]

private theorem filter_pairs (c : List Lit) (f : CNF) :
    ((f.flatMap duplicate).filter (fun b => !(b == once c))).filter (fun b => !(b == twice c)) =
      (f.filter (fun b => !(b == c))).flatMap duplicate := by
  induction f with
  | nil => rfl
  | cons d f ih =>
    have diff := once_ne_twice d c
    have other := Ne.symm (once_ne_twice c d)
    rw [List.flatMap_cons,List.filter_append,List.filter_append,ih]
    change ((([once d,twice d].filter _).filter _) ++ _) = _
    by_cases eq : d = c
    · subst d; simp [other]
    have a : once d ≠ once c := fun e => eq (once_inj e)
    have b : twice d ≠ twice c := fun e => a (List.cons.inj e).2
    simp [diff,other,a,b,eq]
    rfl

private theorem dedup_pairs (f : CNF) :
    (f.flatMap duplicate).eraseDups = f.eraseDups.flatMap duplicate := by
  match f with
  | [] => rfl
  | c :: f =>
    have n := Ne.symm (once_ne_twice c c)
    rw [List.flatMap_cons,List.eraseDups_cons (a := c),List.flatMap_cons]
    change (once c :: twice c :: f.flatMap duplicate).eraseDups = once c :: twice c :: _
    rw [List.eraseDups_cons,List.filter_cons,
      show (!(twice c == once c)) = true by simp [n],if_pos rfl,List.eraseDups_cons,
      filter_pairs,dedup_pairs]
    rfl
termination_by f.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem dedup_boost (f : CNF) : (boost f).eraseDups = boost f.eraseDups := by
  have keep : (f.flatMap duplicate).filter (fun b => !(b == [(0,false)])) =
      f.flatMap duplicate := by
    apply List.filter_eq_self.mpr
    intro x hx
    obtain ⟨c,_,m⟩ := List.mem_flatMap.mp hx
    simp only [duplicate,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl <;> simp [positive]
  rw [boost,boost,List.eraseDups_cons,keep,dedup_pairs]

/-- A uniform producer for unmarked formulas suffices. It receives
ordinary encoded CNF, with at least one indexed variable. The witness
refers to the forest after deduplication, with data slots one and two
preserved by the selector. It need not know the marking algorithm. -/
def Producer : Prop :=
  ∀ k, ∃ (degree c : Nat) (producer : Code) (p : Poly),
    ∀ g, Width g k → 1 ≤ arity g →
      ∃ (r : MarkedForest g.eraseDups k) (t : Nat),
        Run producer (sat g) (query r.single.q) t ∧
        r.single.q.Compact degree ∧
        r.single.q.tests.length ≤ arity g + c * (arity g + 2).log2 ∧
        t ≤ p.atN (SingleTime.input sat g)

private theorem rate_adjust (n c : Nat) :
    n + 1 + c * (n+1+2).log2 ≤ n + (2*c+1) * (n+2).log2 := by
  have one : 1 ≤ (n+2).log2 := (Nat.le_log2 (by omega)).mpr (by simp)
  have double : (n+1+2).log2 ≤ 2 * (n+2).log2 := by
    have le : (n+1+2).log2 ≤ (2*(n+2)).log2 :=
      (Nat.le_log2 (by omega)).mpr
        (Nat.le_trans (Nat.log2_self_le (by omega)) (by omega))
    rw [Nat.log2_two_mul (by omega)] at le
    omega
  have le := Nat.mul_le_mul_left c double
  rw [Nat.mul_left_comm c 2] at le
  rw [Nat.add_mul,Nat.one_mul,Nat.mul_assoc]
  omega

theorem built_of_producer (p : Producer) : Built := by
  intro k
  obtain ⟨degree,c,make,w,emit⟩ := p (k+2)
  let scale : Poly := .add (.mul (.num 11) .arg) (.num 1)
  refine ⟨degree,2*c+1,.seq BoostMachine.code make,
    .add (.add (.mul (.num 165) .arg) (.num 1)) (w.comp scale),?_⟩
  intro f width
  obtain ⟨s,h,le⟩ := BoostMachine.run f
  have call := emit (boost f) (boost_width width) (by rw [boost_arity_eq];omega)
  rw [dedup_boost] at call
  obtain ⟨r,t,run,small,bound,cost⟩ := call
  refine ⟨r,_,Exec.seq h run,small,?_,?_⟩
  · rw [boost_arity_eq] at bound
    exact Nat.le_trans bound (rate_adjust _ _)
  have size : SingleTime.input sat (boost f) ≤ scale.atN (SingleTime.input sat f) := by
    have := BoostMachine.output_bound f
    simp only [SingleTime.input,scale,Poly.atN,boost_arity_eq]
    omega
  have upper := Nat.le_trans cost (w.mono size)
  change s+t+1 ≤ 165*(arity f + (sat f).length) + 1 + w.atN (scale.atN (SingleTime.input sat f))
  omega

theorem lower_bound (hard : SETH sat) (p : Producer) (d : Nat) (hd : d ≥ 2) :
    ∃ degree, ¬FastOrderRate query SelectFlag.order degree d :=
  SelectFlag.no_faster_order hard (built_of_producer p) d hd

#print axioms BoostMachine.run
#print axioms dedup_boost
#print axioms built_of_producer
#print axioms lower_bound
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.SelectFlag
