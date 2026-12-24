import HandlerSCTSelectBitsBoost

/-!
Deduplicate clauses on bit stacks before applying the marker transform.
The outer loop emits the first remaining record and filters further
copies out of the unread suffix. Each filter restores its key before
visiting the next record. Only bit operations are charged.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.SelectFlag.DedupMachine
open SingleTime SingleSAT SelectBits

/-- Input, reversed output, key, counter, comparison string, reversed
surviving suffix, temporary key storage and emitted record count. -/
private def reg (x y k c w s z n : Bits) : Stacks
  | 0 => x
  | 1 => y
  | 2 => k
  | 3 => c
  | 4 => w
  | 5 => s
  | 6 => z
  | 7 => n
  | _ => []

private theorem initial (x : Bits) : SingleTime.start x = reg x [] [] [] [] [] [] [] := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

variable {x y k c w s z n : Bits}

private theorem put0 (r : Bits) :
    put (reg x y k c w s z n) 0 r = reg r y k c w s z n := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

private theorem push0 (b : Bool) :
    Exec (.push 0 b) (reg x y k c w s z n) (reg (b::x) y k c w s z n) 1 := by
  have a := Exec.push (m := reg x y k c w s z n) (i := 0) (b := b)
  rw [put0] at a
  exact a

private theorem pop0 (b : Bool) :
    Exec (.pop 0) (reg (b::x) y k c w s z n) (reg x y k c w s z n) 1 := by
  have a := Exec.pop (m := reg (b::x) y k c w s z n) (i := 0)
  rw [put0] at a
  exact a

private theorem put1 (r : Bits) :
    put (reg x y k c w s z n) 1 r = reg x r k c w s z n := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

private theorem push1 (b : Bool) :
    Exec (.push 1 b) (reg x y k c w s z n) (reg x (b::y) k c w s z n) 1 := by
  have a := Exec.push (m := reg x y k c w s z n) (i := 1) (b := b)
  rw [put1] at a
  exact a

private theorem pop1 (b : Bool) :
    Exec (.pop 1) (reg x (b::y) k c w s z n) (reg x y k c w s z n) 1 := by
  have a := Exec.pop (m := reg x (b::y) k c w s z n) (i := 1)
  rw [put1] at a
  exact a

private theorem put2 (r : Bits) :
    put (reg x y k c w s z n) 2 r = reg x y r c w s z n := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

private theorem push2 (b : Bool) :
    Exec (.push 2 b) (reg x y k c w s z n) (reg x y (b::k) c w s z n) 1 := by
  have a := Exec.push (m := reg x y k c w s z n) (i := 2) (b := b)
  rw [put2] at a
  exact a

private theorem pop2 (b : Bool) :
    Exec (.pop 2) (reg x y (b::k) c w s z n) (reg x y k c w s z n) 1 := by
  have a := Exec.pop (m := reg x y (b::k) c w s z n) (i := 2)
  rw [put2] at a
  exact a

private theorem put3 (r : Bits) :
    put (reg x y k c w s z n) 3 r = reg x y k r w s z n := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

private theorem push3 (b : Bool) :
    Exec (.push 3 b) (reg x y k c w s z n) (reg x y k (b::c) w s z n) 1 := by
  have a := Exec.push (m := reg x y k c w s z n) (i := 3) (b := b)
  rw [put3] at a
  exact a

private theorem pop3 (b : Bool) :
    Exec (.pop 3) (reg x y k (b::c) w s z n) (reg x y k c w s z n) 1 := by
  have a := Exec.pop (m := reg x y k (b::c) w s z n) (i := 3)
  rw [put3] at a
  exact a

private theorem put4 (r : Bits) :
    put (reg x y k c w s z n) 4 r = reg x y k c r s z n := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

private theorem push4 (b : Bool) :
    Exec (.push 4 b) (reg x y k c w s z n) (reg x y k c (b::w) s z n) 1 := by
  have a := Exec.push (m := reg x y k c w s z n) (i := 4) (b := b)
  rw [put4] at a
  exact a

private theorem pop4 (b : Bool) :
    Exec (.pop 4) (reg x y k c (b::w) s z n) (reg x y k c w s z n) 1 := by
  have a := Exec.pop (m := reg x y k c (b::w) s z n) (i := 4)
  rw [put4] at a
  exact a

private theorem put5 (r : Bits) :
    put (reg x y k c w s z n) 5 r = reg x y k c w r z n := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

private theorem push5 (b : Bool) :
    Exec (.push 5 b) (reg x y k c w s z n) (reg x y k c w (b::s) z n) 1 := by
  have a := Exec.push (m := reg x y k c w s z n) (i := 5) (b := b)
  rw [put5] at a
  exact a

private theorem pop5 (b : Bool) :
    Exec (.pop 5) (reg x y k c w (b::s) z n) (reg x y k c w s z n) 1 := by
  have a := Exec.pop (m := reg x y k c w (b::s) z n) (i := 5)
  rw [put5] at a
  exact a

private theorem put6 (r : Bits) :
    put (reg x y k c w s z n) 6 r = reg x y k c w s r n := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

private theorem push6 (b : Bool) :
    Exec (.push 6 b) (reg x y k c w s z n) (reg x y k c w s (b::z) n) 1 := by
  have a := Exec.push (m := reg x y k c w s z n) (i := 6) (b := b)
  rw [put6] at a
  exact a

private theorem pop6 (b : Bool) :
    Exec (.pop 6) (reg x y k c w s (b::z) n) (reg x y k c w s z n) 1 := by
  have a := Exec.pop (m := reg x y k c w s (b::z) n) (i := 6)
  rw [put6] at a
  exact a

private theorem put7 (r : Bits) :
    put (reg x y k c w s z n) 7 r = reg x y k c w s z r := by
  funext i
  match i with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | _+8 => rfl

private theorem push7 (b : Bool) :
    Exec (.push 7 b) (reg x y k c w s z n) (reg x y k c w s z (b::n)) 1 := by
  have a := Exec.push (m := reg x y k c w s z n) (i := 7) (b := b)
  rw [put7] at a
  exact a

private theorem pop7 (b : Bool) :
    Exec (.pop 7) (reg x y k c w s z (b::n)) (reg x y k c w s z n) 1 := by
  have a := Exec.pop (m := reg x y k c w s z (b::n)) (i := 7)
  rw [put7] at a
  exact a

private def store : Bool → Bits → Bits → Bits → Bits → Bits → Bits → Bits → Bits → Stacks
  | true,x,y,k,c,w,s,z,n => reg x y k c w s z n
  | false,x,y,k,c,w,s,z,n => reg x s w c k y z n

private def copy (m b : Bool) := Code.seq (.pop 0)
  (.seq (.push (if m then 1 else 5) b) (.push (if m then 2 else 4) b))

private theorem copy_run (m b : Bool) :
    Exec (copy m b) (store m (b::x) y k c w s z n)
      (store m x (b::y) (b::k) c w s z n) 5 := by
  cases m
  · exact .seq (pop0 b) (.seq (push5 b) (push4 b))
  exact .seq (pop0 b) (.seq (push1 b) (push2 b))

private theorem inc (m : Bool) : Exec (.push 3 true) (store m x y k c w s z n)
    (store m x y k (true::c) w s z n) 1 := by cases m <;> exact push3 true

private theorem dec (m : Bool) : Exec (.pop 3) (store m x y k (true::c) w s z n)
    (store m x y k c w s z n) 1 := by cases m <;> exact pop3 true

@[simp] private theorem stack0 (m : Bool) : store m x y k c w s z n 0 = x := by cases m <;> rfl
@[simp] private theorem stack3 (m : Bool) : store m x y k c w s z n 3 = c := by cases m <;> rfl

private def count (m : Bool) := Code.loop 0 (some false) (.seq (copy m true) (.push 3 true))
private def digits (m : Bool) := Code.loop 0 (some false) (copy m true)
private def sign (m : Bool) := Code.branch 0 (some true) (copy m true) (copy m false)
private def one (m : Bool) := Code.seq (sign m)
  (.seq (digits m) (.seq (copy m false) (.pop 3)))
private def record (m : Bool) := Code.seq (count m)
  (.seq (copy m false) (.loop 3 none (one m)))

private theorem count_run (m : Bool) (i : Nat) :
    Exec (count m) (store m (num i x) y k c w s z n)
      (store m (false::x) (List.replicate i true ++ y) (List.replicate i true ++ k)
        (List.replicate i true ++ c) w s z n) (8*i+1) := by
  induction i generalizing y k c with
  | zero => exact .stop (by simp [num])
  | succ i ih =>
    rw [show num (i+1) x = true :: num i x by simp [num,List.replicate_succ],
      List.replicate_succ',List.append_assoc,List.append_assoc,List.append_assoc,
      List.singleton_append,List.singleton_append,List.singleton_append,
      Nat.mul_succ,show 8*i+8+1 = 7+(8*i+1)+1 by omega]
    exact .more (by simp) (.seq (copy_run m true) (inc m)) ih

private theorem digits_run (m : Bool) (i : Nat) :
    Exec (digits m) (store m (num i x) y k c w s z n)
      (store m (false::x) (List.replicate i true ++ y) (List.replicate i true ++ k)
        c w s z n) (6*i+1) := by
  induction i generalizing y k with
  | zero => exact .stop (by simp [num])
  | succ i ih =>
    rw [show num (i+1) x = true :: num i x by simp [num,List.replicate_succ],
      List.replicate_succ',List.append_assoc,List.append_assoc,
      List.singleton_append,List.singleton_append,
      Nat.mul_succ,show 6*i+6+1 = 5+(6*i+1)+1 by omega]
    exact .more (by simp) (copy_run m true) ih

private theorem sign_run (m b : Bool) :
    Exec (sign m) (store m (b::x) y k c w s z n)
      (store m x (b::y) (b::k) c w s z n) 6 := by
  cases b
  · exact .no (by simp) (copy_run m false)
  exact .yes (by simp) (copy_run m true)

private theorem one_run (m : Bool) (l : Lit) :
    Exec (one m) (store m (lit l x) y k (true::c) w s z n)
      (store m x ((lit l []).reverse ++ y) ((lit l []).reverse ++ k) c w s z n)
      (6*l.1+16) := by
  obtain ⟨i,b⟩ := l
  rw [show 6*(i,b).1+16 = 6 + (6*i+1+(5+1+1)+1)+1 by simp;omega]
  simp only [lit,num,List.reverse_cons,List.reverse_append,List.reverse_replicate,
    List.append_assoc,List.reverse_nil,List.cons_append,List.nil_append]
  have h := Exec.seq (sign_run (x := num i x) (y := y) (k := k) (c := true::c)
    (w := w) (s := s) (z := z) (n := n) m b) (Exec.seq (digits_run m i)
      (Exec.seq (copy_run m false) (dec m)))
  exact h

private def lits (ls : List Lit) : Bits := ls.foldr lit []
private def item (ls : List Lit) := table lit ls []
private def rows (f : CNF) := f.foldr (table lit) []

private theorem lits_cons (l : Lit) (ls : List Lit) :
    lits (l::ls) = lit l [] ++ lits ls := by simp [lits,lit,num]

private theorem rows_cons (ls : List Lit) (f : CNF) :
    rows (ls::f) = item ls ++ rows f := by
  suffices ∀ r, ls.foldr lit r = lits ls ++ r by
    change num ls.length (ls.foldr lit (rows f)) = _
    rw [this]
    simp [item,table,num,lits]
  intro r
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    rw [lits_cons,List.foldr_cons,ih]
    simp [lit,num]

private theorem item_size (ls : List Lit) :
    (item ls).length = ls.length + 1 + (lits ls).length := by rw [item,table,num_length]; rfl

private theorem item_inj {a b : List Lit} (e : item a = item b) : a = b := by
  have eq : sat [a] = sat [b] := congrArg (num 1) e
  have := congrArg readSAT eq
  simpa [sat_roundtrip] using this

private theorem lits_run (m : Bool) (ls : List Lit) :
    Exec (.loop 3 none (one m))
      (store m (lits ls ++ x) y k (List.replicate ls.length true) w s z n)
      (store m x ((lits ls).reverse ++ y) ((lits ls).reverse ++ k) [] w s z n)
      (6*(lits ls).length + 5*ls.length + 1) := by
  induction ls generalizing y k with
  | nil => exact .stop (by simp)
  | cons l ls ih =>
    have eq : lit l [] ++ lits ls ++ x = lit l (lits ls ++ x) := by simp [lit,num]
    rw [lits_cons,eq,List.length_append,show (lit l []).length = l.1 + 2 by simp [lit,num],
      List.length_cons,List.replicate_succ,List.reverse_append,List.append_assoc,List.append_assoc]
    rw [show 6*(l.1+2+(lits ls).length)+5*(ls.length+1)+1 =
      (6*l.1+16)+(6*(lits ls).length+5*ls.length+1)+1 by omega]
    exact .more (by simp) (one_run m l) ih

private theorem record_run (m : Bool) (ls : List Lit) :
    Exec (record m)
      (store m (item ls ++ x) y k [] w s z n)
      (store m x ((item ls).reverse ++ y) ((item ls).reverse ++ k) [] w s z n)
      (6*(lits ls).length + 13*ls.length + 9) := by
  have a := count_run (x := lits ls ++ x) (y := y) (k := k) (c := []) (w := w) (s := s)
    (z := z) (n := n) m ls.length
  rw [List.append_nil] at a
  have h := Exec.seq a (Exec.seq (copy_run m false) (lits_run m ls))
  have eq : item ls ++ x = num ls.length (lits ls ++ x) := by simp [item,table,num,lits]
  rw [eq,show item ls = List.replicate ls.length true ++ false::lits ls by rfl,
    List.reverse_append,List.reverse_cons,List.reverse_replicate]
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [show 6*(lits ls).length+13*ls.length+9 =
    (8*ls.length+1)+(5+(6*(lits ls).length+5*ls.length+1)+1)+1 by omega]
  exact h

/-- Compare the two reversed records. Move the key onto stack six.
A mismatch leaves a marker in the now unused counter on stack three. -/
private def compareBit (b : Bool) := Code.seq (.pop 2) (.seq (.push 6 b)
  (.branch 4 (some b) (.pop 4) (.push 3 true)))
private def compareStep := Code.branch 2 (some true) (compareBit true) (compareBit false)
private def compareAll := Code.loop 2 none compareStep

private theorem step_run (b : Bool) :
    ∃ a v, Exec compareStep (reg x y (b::k) c w s z n) (reg x y k a v s (b::z) n) 7 ∧
      (a = [] ∧ k = v ↔ c = [] ∧ b::k = w) ∧ a.length + v.length ≤ c.length+w.length+1 := by
  have pick {a v} (h : Exec (Code.branch 4 (some b) (.pop 4) (.push 3 true))
      (reg x y k c w s (b::z) n) (reg x y k a v s (b::z) n) 2) :
      Exec compareStep (reg x y (b::k) c w s z n) (reg x y k a v s (b::z) n) 7 := by
    have e := Exec.seq (pop2 b) (Exec.seq (push6 b) h)
    cases b
    · exact .no (by simp [reg]) e
    exact .yes rfl e
  by_cases h : w.head? = some b
  · cases w with
    | nil => contradiction
    | cons q w =>
      obtain rfl := Option.some.inj h
      refine ⟨c,w,pick (.yes rfl (pop4 q)),by simp,?_⟩
      simp;omega
  refine ⟨true::c,w,pick (.no h (push3 true)),?_,?_⟩
  · have ne : b::k ≠ w := by rintro rfl;exact h rfl
    simp [ne]
  simp only [List.length_cons];omega

private theorem compare_run (k w : Bits) :
    ∃ a v, Exec compareAll (reg x y k c w s z n)
      (reg x y [] a v s (k.reverse ++ z) n) (8*k.length+1) ∧
      (a = [] ∧ v = [] ↔ c = [] ∧ k = w) ∧ a.length + v.length ≤ c.length+w.length+k.length := by
  induction k generalizing w c z with
  | nil =>
    refine ⟨c,w,.stop rfl,?_,by simp⟩
    simp [eq_comm]
  | cons b k ih =>
    obtain ⟨a,v,e,both,len⟩ := step_run (x := x) (y := y) (k := k) (c := c) (w := w)
      (s := s) (z := z) (n := n) b
    obtain ⟨d,t,next,ok,le⟩ := ih (c := a) (z := b::z) v
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.mul_succ,
      show 8*k.length+8+1 = 7+(8*k.length+1)+1 by omega]
    exact ⟨d,t,.more (by simp [reg]) e next,ok.trans both,by omega⟩

private def moveBit (i : Nat) (b : Bool) := Code.seq (.pop i) (.push 0 b)
private def move (i : Nat) := Code.loop i none
  (.branch i (some true) (moveBit i true) (moveBit i false))

private theorem move5 (s : Bits) :
    Exec (move 5) (reg x y k c w s z n) (reg (s.reverse ++ x) y k c w [] z n) (5*s.length+1) := by
  induction s generalizing x with
  | nil => exact .stop rfl
  | cons b bs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.mul_succ,
      show 5*bs.length+5+1 = 4+(5*bs.length+1)+1 by omega]
    cases b
    · exact .more (by simp [reg]) (.no (by simp [reg]) (.seq (pop5 false) (push0 false))) ih
    exact .more (by simp [reg]) (.yes rfl (.seq (pop5 true) (push0 true))) ih

private theorem move1 (y : Bits) :
    Exec (move 1) (reg x y k c w s z n) (reg (y.reverse ++ x) [] k c w s z n) (5*y.length+1) := by
  induction y generalizing x with
  | nil => exact .stop rfl
  | cons b bs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.mul_succ,
      show 5*bs.length+5+1 = 4+(5*bs.length+1)+1 by omega]
    cases b
    · exact .more (by simp [reg]) (.no (by simp [reg]) (.seq (pop1 false) (push0 false))) ih
    exact .more (by simp [reg]) (.yes rfl (.seq (pop1 true) (push0 true))) ih

private theorem move7 (n : Bits) :
    Exec (move 7) (reg x y k c w s z n) (reg (n.reverse ++ x) y k c w s z []) (5*n.length+1) := by
  induction n generalizing x with
  | nil => exact .stop rfl
  | cons b bs ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.mul_succ,
      show 5*bs.length+5+1 = 4+(5*bs.length+1)+1 by omega]
    cases b
    · exact .more (by simp [reg]) (.no (by simp [reg]) (.seq (pop7 false) (push0 false))) ih
    exact .more (by simp [reg]) (.yes rfl (.seq (pop7 true) (push0 true))) ih

private def clear (i : Nat) := Code.loop i none (.pop i)

private theorem clear2 (k : Bits) :
    Exec (clear 2) (reg x y k c w s z n) (reg x y [] c w s z n) (2*k.length+1) := by
  induction k with
  | nil => exact .stop rfl
  | cons b bs ih =>
    rw [List.length_cons,Nat.mul_succ,show 2*bs.length+2+1 = 1+(2*bs.length+1)+1 by omega]
    exact .more (by simp [reg]) (pop2 b) ih

private theorem clear3 (c : Bits) :
    Exec (clear 3) (reg x y k c w s z n) (reg x y k [] w s z n) (2*c.length+1) := by
  induction c with
  | nil => exact .stop rfl
  | cons b bs ih =>
    rw [List.length_cons,Nat.mul_succ,show 2*bs.length+2+1 = 1+(2*bs.length+1)+1 by omega]
    exact .more (by simp [reg]) (pop3 b) ih

private theorem clear4 (w : Bits) :
    Exec (clear 4) (reg x y k c w s z n) (reg x y k c [] s z n) (2*w.length+1) := by
  induction w with
  | nil => exact .stop rfl
  | cons b bs ih =>
    rw [List.length_cons,Nat.mul_succ,show 2*bs.length+2+1 = 1+(2*bs.length+1)+1 by omega]
    exact .more (by simp [reg]) (pop4 b) ih

private def restoreBit (drop b : Bool) := Code.seq (.pop 6)
  (.seq (.push 2 b) (if drop then .pop 5 else .skip))
private def restore (drop : Bool) := Code.loop 6 none
  (.branch 6 (some true) (restoreBit drop true) (restoreBit drop false))

private theorem restore_run (drop : Bool) (z b : Bits) (len : z.length = b.length) :
    Exec (restore drop) (reg x y k c w (if drop then b ++ s else s) z n)
      (reg x y (z.reverse ++ k) c w s [] n) (7*z.length+1) := by
  induction z generalizing k b with
  | nil =>
    simp only [List.length_nil,eq_comm (a := 0),List.length_eq_zero_iff] at len
    subst b
    simp only [List.nil_append,ite_self]
    exact .stop rfl
  | cons u us ih =>
    cases b with
    | nil => simp at len
    | cons v vs =>
      have act : Exec (if drop then .pop 5 else .skip)
          (reg x y (u::k) c w (if drop then (v::vs) ++ s else s) us n)
          (reg x y (u::k) c w (if drop then vs ++ s else s) us n) 1 := by
        cases drop
        · exact .skip
        exact pop5 v
      have step := Exec.seq (pop6 u) (Exec.seq (push2 u) act)
      rw [List.reverse_cons,List.append_assoc,List.singleton_append,List.length_cons,Nat.mul_succ,
        show 7*us.length+7+1 = 6+(7*us.length+1)+1 by omega]
      cases u
      · exact .more (by simp [reg]) (.no (by simp [reg]) step) (ih _ (Nat.succ.inj len))
      exact .more (by simp [reg]) (.yes rfl step) (ih _ (Nat.succ.inj len))

private def decideCopy := Code.branch 3 none
    (.branch 4 none (restore true) (restore false)) (restore false)
private def clean := Code.seq decideCopy (.seq (clear 3) (clear 4))

private theorem clean_run (a v b k : Bits) (ok : a = [] ∧ v = [] ↔ k = b) :
    ∃ t, Exec clean (reg x y [] a v (b ++ s) k.reverse n)
      (reg x y k [] [] (if k = b then s else b ++ s) [] n) t ∧
      t ≤ 7*k.length + 2*(a.length+v.length) + 7 := by
  have keep := restore_run (x := x) (y := y) (k := []) (c := a) (w := v)
    (s := b ++ s) (n := n) false k.reverse k List.length_reverse
  simp only [Bool.false_eq_true,if_false,List.reverse_reverse,List.append_nil,
    List.length_reverse] at keep
  have pick : ∃ t, Exec decideCopy (reg x y [] a v (b ++ s) k.reverse n)
      (reg x y k a v (if k = b then s else b ++ s) [] n) t ∧ t ≤ 7*k.length+3 := by
    by_cases eq : k = b
    · obtain ⟨rfl,rfl⟩ := ok.mpr eq
      rw [if_pos eq]
      have drop := restore_run (x := x) (y := y) (k := []) (c := []) (w := [])
        (s := s) (n := n) true k.reverse b (by simp [eq])
      simp only [if_true,List.reverse_reverse,List.append_nil,List.length_reverse] at drop
      exact ⟨_,.yes rfl (.yes rfl drop),Nat.le_refl _⟩
    rw [if_neg eq]
    by_cases none : a = []
    · have ne : v ≠ [] := fun h => eq (ok.mp ⟨none,h⟩)
      exact ⟨_,.yes (by simp [reg,none]) (.no (by simp [reg,ne]) keep),Nat.le_refl _⟩
    exact ⟨_,.no (by simp [reg,none]) keep,by omega⟩
  obtain ⟨t,h,le⟩ := pick
  exact ⟨_,.seq h (.seq (clear3 a) (clear4 v)),by omega⟩

private def candidate := Code.seq (record false) (.seq compareAll clean)
private def filterRows := Code.loop 0 none candidate

private theorem candidate_run (a b : List Lit) (x y s n : Bits) :
    ∃ t, Exec candidate (reg (item b ++ x) y (item a).reverse [] [] s [] n)
      (reg x y (item a).reverse [] []
        (if b = a then s else (item b).reverse ++ s) [] n) t ∧
      t + 1 ≤ (17*(item a).length + 26) * (item b).length := by
  have first := record_run (x := x) (y := s) (k := []) (w := (item a).reverse)
    (s := y) (z := []) (n := n) false b
  simp only [store,List.append_nil] at first
  obtain ⟨d,v,compare,ok,len⟩ := compare_run (x := x) (y := y) (c := [])
    (s := (item b).reverse ++ s) (z := []) (n := n) (item a).reverse (item b).reverse
  simp only [List.append_nil,true_and,List.length_nil,Nat.zero_add,List.length_reverse] at compare ok len
  obtain ⟨u,clear,le⟩ := clean_run (x := x) (y := y) (s := s) (n := n) d v _ _ ok
  have eq : (item a).reverse = (item b).reverse ↔ b = a := by
    constructor
    · intro h; exact (item_inj (List.reverse_inj.mp h)).symm
    rintro rfl; rfl
  simp only [eq] at clear
  refine ⟨_,.seq first (.seq compare clear),?_⟩
  rw [List.length_reverse] at le
  have pos : 0 < (item b).length := by rw [item_size];omega
  have mult := Nat.le_mul_of_pos_right (17*(item a).length) pos
  rw [Nat.add_mul]
  have := item_size b
  omega

private def diff (a : List Lit) (f : CNF) := f.filter (fun b => !(b == a))

private theorem filter_run (a : List Lit) (f : CNF) (y s n : Bits) :
    ∃ t, Exec filterRows (reg (rows f) y (item a).reverse [] [] s [] n)
      (reg [] y (item a).reverse [] [] ((rows (diff a f)).reverse ++ s) [] n) t ∧
      t ≤ (17*(item a).length + 26) * (rows f).length + 1 := by
  induction f generalizing s with
  | nil =>
    refine ⟨1,.stop rfl,?_⟩
    simp [rows]
  | cons b f ih =>
    obtain ⟨u,step,le⟩ := candidate_run a b (rows f) y s n
    obtain ⟨v,tail,cap⟩ := ih (if b = a then s else (item b).reverse ++ s)
    have ne : (rows (b::f)).head? ≠ none := by
      intro e
      have l := congrArg List.length (List.head?_eq_none_iff.mp e)
      rw [rows_cons,List.length_append,item_size,List.length_nil] at l
      omega
    have eq : (rows (diff a (b::f))).reverse ++ s =
        (rows (diff a f)).reverse ++ (if b = a then s else (item b).reverse ++ s) := by
      by_cases same : b = a
      · simp [diff,same]
      simp [diff,same,rows_cons,List.reverse_append]
    rw [rows_cons] at ne
    rw [rows_cons,eq,List.length_append,Nat.mul_add]
    exact ⟨_,.more ne step tail,by omega⟩

private theorem diff_size (a : List Lit) (f : CNF) :
    (rows (diff a f)).length ≤ (rows f).length := by
  induction f with
  | nil => exact Nat.le_refl _
  | cons b f ih =>
    rw [rows_cons,List.length_append]
    by_cases eq : b = a
    · simp only [diff,eq,List.filter_cons_of_neg,beq_self_eq_true,Bool.not_true,
        Bool.false_eq_true,not_false_eq_true]
      exact Nat.le_trans ih (Nat.le_add_left ..)
    have e : diff a (b::f) = b :: diff a f := by simp [diff,eq]
    rw [e,rows_cons,List.length_append]
    exact Nat.add_le_add_left ih _

private def next := Code.seq (record true)
  (.seq filterRows (.seq (clear 2) (.seq (move 5) (.push 7 true))))
private def process := Code.loop 0 none next

private theorem next_run (a : List Lit) (f : CNF) (y n : Bits) :
    ∃ t, Exec next (reg (rows (a::f)) y [] [] [] [] [] n)
      (reg (rows (diff a f)) ((item a).reverse ++ y) [] [] [] [] [] (true::n)) t ∧
      t + 1 ≤ 15*(item a).length + 17*(item a).length*(rows f).length +
        31*(rows f).length + 9 := by
  have first := record_run (x := rows f) (y := y) (k := []) (w := [])
    (s := []) (z := []) (n := n) true a
  simp only [store,List.append_nil] at first
  obtain ⟨u,mid,le⟩ := filter_run a f ((item a).reverse ++ y) [] n
  rw [List.append_nil] at mid
  have endStep := Exec.seq mid (Exec.seq (clear2 _) (Exec.seq (move5 _) (push7 true)))
  rw [List.reverse_reverse,List.append_nil,List.length_reverse,List.length_reverse] at endStep
  rw [rows_cons]
  refine ⟨_,.seq first endStep,?_⟩
  rw [Nat.add_mul] at le
  have := item_size a
  have := diff_size a f
  omega

private theorem amortized {a r m t u : Nat} (positive : 0 < a) (bound : m ≤ r)
    (step : t + 1 ≤ 15*a + 17*a*r + 31*r + 9) (rest : u ≤ 24*m*m + 1) :
    t+u+1 ≤ 24*(a+r)*(a+r)+1 := by
  have a2 := Nat.le_mul_of_pos_left a positive
  have as := Nat.le_mul_of_pos_left r positive
  have mm := Nat.mul_le_mul bound bound
  simp only [Nat.mul_add,Nat.add_mul,Nat.mul_assoc,Nat.mul_comm r a] at *
  omega

private theorem process_run (f : CNF) (y n : Bits) :
    ∃ t, Exec process (reg (rows f) y [] [] [] [] [] n)
      (reg [] ((rows f.eraseDups).reverse ++ y) [] [] [] [] []
        (List.replicate f.eraseDups.length true ++ n)) t ∧
      t ≤ 24*(rows f).length*(rows f).length + 1 := by
  match f with
  | [] => exact ⟨1,.stop rfl,Nat.le_refl _⟩
  | a :: f =>
    obtain ⟨u,h,le⟩ := next_run a f y n
    obtain ⟨v,r,cap⟩ := process_run (diff a f) ((item a).reverse ++ y) (true::n)
    have ne : (rows (a::f)).head? ≠ none := by
      intro e
      have l := congrArg List.length (List.head?_eq_none_iff.mp e)
      rw [rows_cons,List.length_append,item_size,List.length_nil] at l
      omega
    rw [show (a::f).eraseDups = a::(diff a f).eraseDups from List.eraseDups_cons,
      rows_cons a (diff a f).eraseDups,List.reverse_append,List.append_assoc,List.length_cons,
      List.replicate_succ',List.append_assoc,List.singleton_append]
    refine ⟨_,.more ne h r,?_⟩
    rw [rows_cons,List.length_append]
    exact amortized (by rw [item_size];omega) (diff_size a f) le cap
termination_by f.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem rows_size (f : CNF) :
    (rows f.eraseDups).length ≤ (rows f).length ∧ f.eraseDups.length ≤ f.length := by
  match f with
  | [] => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | a::f =>
    obtain ⟨r,l⟩ := rows_size (diff a f)
    have len : (diff a f).length ≤ f.length := List.length_filter_le _ _
    rw [show (a::f).eraseDups = a::(diff a f).eraseDups from List.eraseDups_cons,
      rows_cons a (diff a f).eraseDups,rows_cons,List.length_append,List.length_append,
      List.length_cons,List.length_cons]
    exact ⟨Nat.add_le_add_left (Nat.le_trans r (diff_size a f)) _,
      Nat.succ_le_succ (Nat.le_trans l len)⟩
termination_by f.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem sat_size_eq (f : CNF) :
    (sat f).length = f.length + 1 + (rows f).length := num_length _ _

theorem dedup_size (f : CNF) : (sat f.eraseDups).length ≤ (sat f).length := by
  have := rows_size f
  rw [sat_size_eq,sat_size_eq]
  omega

private def skipCount := Code.loop 0 (some false) (.pop 0)

private theorem skip_run (i : Nat) (x : Bits) :
    Exec skipCount (reg (num i x) [] [] [] [] [] [] []) (reg (false::x) [] [] [] [] [] [] [])
      (2*i+1) := by
  induction i with
  | zero => exact .stop rfl
  | succ i ih =>
    rw [show num (i+1) x = true :: num i x by simp [num,List.replicate_succ],
      Nat.mul_succ,show 2*i+2+1 = 1+(2*i+1)+1 by omega]
    exact .more (by simp [reg]) (pop0 true) ih

/-- Reads the original header, removes repetitions in the original
order and supplies the new header. No scratch stack is left live. -/
def code := Code.seq (.seq skipCount (.pop 0))
  (.seq process (.seq (move 1) (.seq (.push 0 false) (move 7))))

theorem run (f : CNF) :
    ∃ t, Run code (sat f) (sat f.eraseDups) t ∧
      t ≤ 24*(sat f).length*(sat f).length + 7*(sat f).length + 12 := by
  have begin := Exec.seq (skip_run f.length (rows f)) (pop0 false)
  obtain ⟨t,h,le⟩ := process_run f [] []
  simp only [List.append_nil] at h
  have all := Exec.seq begin (Exec.seq h (Exec.seq (move1 _)
    (Exec.seq (push0 false) (move7 _))))
  rw [List.reverse_reverse,List.append_nil,List.reverse_replicate,
    List.length_reverse,List.length_replicate] at all
  unfold Run
  rw [initial,initial]
  refine ⟨_,all,?_⟩
  have small := rows_size f
  have e := sat_size_eq f
  have inc : (rows f).length ≤ (sat f).length := by omega
  have q := Nat.mul_le_mul (Nat.mul_le_mul_left 24 inc) inc
  omega

/-- Preprocessing and marking are uniform, even across clause widths.
The bound is quadratic in the number of input bits. -/
def prepare := Code.seq code BoostMachine.code

def cost : Poly := .add (.add (.mul (.mul (.num 24) .arg) .arg)
    (.mul (.num 172) .arg)) (.num 13)

theorem prepare_run (f : CNF) :
    ∃ t, Run prepare (sat f) (sat (boost f.eraseDups)) t ∧ t ≤ cost.atN (sat f).length := by
  obtain ⟨t,h,le⟩ := run f
  obtain ⟨u,b,cap⟩ := BoostMachine.run f.eraseDups
  refine ⟨_,Exec.seq h b,?_⟩
  have small := dedup_size f
  simp only [cost,Poly.atN]
  omega

/-- Charge a subsequent finite program against its actual input size
after normalization. The new degree can be chosen uniformly for a
given polynomial bound on that program. -/
def after (p : Code) := Code.seq prepare p

def charge (p : Poly) : Poly :=
  .add (.add cost (p.comp (.add (.mul (.num 11) .arg) (.num 1)))) (.num 1)

theorem after_run {f : CNF} {p : Code} {w : Poly} {y : Bits}
    (call : ∃ t, Run p (sat (boost f.eraseDups)) y t ∧
      t ≤ w.atN (SingleTime.input sat (boost f.eraseDups))) :
    ∃ t, Run (after p) (sat f) y t ∧ t ≤ (charge w).atN (SingleTime.input sat f) := by
  obtain ⟨t,h,le⟩ := prepare_run f
  obtain ⟨u,e,cap⟩ := call
  have size : SingleTime.input sat (boost f.eraseDups) ≤
      11*SingleTime.input sat f + 1 := by
    have a := dedup_size f
    have b := BoostMachine.output_bound f.eraseDups
    simp only [SingleTime.input,boost_arity_eq,arity_dedup]
    omega
  have len : (sat f).length ≤ SingleTime.input sat f := Nat.le_add_left _ _
  exact ⟨_,Exec.seq h e,Nat.add_le_add_right
    (Nat.add_le_add (Nat.le_trans le (cost.mono len)) (Nat.le_trans cap (w.mono size))) 1⟩

#print axioms after_run
#print axioms run
#print axioms prepare_run
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.SelectFlag.DedupMachine
