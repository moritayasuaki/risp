import Std

/-!
From k-CNF to not-all-equal triples. Index 0 supplies the reference
colour. Original variables use positive even indices. Every distinct
nonempty clause suffix gets one odd index. Sharing a suffix is safe
because a satisfying assignment can give it the OR of its literals.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.SingleSAT

abbrev Lit := Nat × Bool
abbrev CNF := List (List Lit)
abbrev NAE := List (Lit × Lit × Lit)

def holds (a : Nat → Bool) (l : Lit) : Bool := a l.1 == l.2

def mixed (a : Nat → Bool) (t : Lit × Lit × Lit) : Prop :=
  ¬ (holds a t.1 = holds a t.2.1 ∧ holds a t.2.1 = holds a t.2.2)

def Sat (f : CNF) : Prop := ∃ a, ∀ c ∈ f, c.any (holds a) = true
def NaeSat (g : NAE) : Prop := ∃ a, ∀ t ∈ g, mixed a t
def Width (f : CNF) (k : Nat) : Prop := ∀ c ∈ f, c.length ≤ k

private def tails : List Lit → CNF
  | [] => []
  | x::xs => (x::xs) :: tails xs

private def zero : Lit := (0,true)
private def original (l : Lit) : Lit := (2*l.1+2,l.2)
private def neg (l : Lit) : Lit := (l.1,!l.2)
private def bit (ts : CNF) : List Lit → Lit
  | [] => zero
  | x::xs => (2 * ts.idxOf (x::xs) + 1,true)

/-- If both inputs have the reference colour, the output must
also have that colour. Otherwise the OR assignment is admissible. -/
private def gates (ts : CNF) : List Lit → NAE
  | [] => []
  | x::xs => (original x, bit ts xs, neg (bit ts (x::xs))) :: gates ts xs

private def emit (ts : CNF) (c : List Lit) : NAE :=
  (zero,zero,bit ts c) :: gates ts c

def encode (f : CNF) : NAE := f.flatMap (emit (f.flatMap tails))

private theorem gate_count (ts : CNF) (c : List Lit) : (gates ts c).length = c.length := by
  induction c <;> simp_all [gates]

theorem encode_length {f : CNF} {k : Nat} (h : Width f k) :
    (encode f).length ≤ (k+1) * f.length := by
  unfold encode
  generalize f.flatMap tails = ts
  induction f with
  | nil => simp
  | cons c cs ih =>
    have hd := h c List.mem_cons_self
    have tl := ih (fun d m => h d (List.mem_cons_of_mem _ m))
    rw [List.flatMap_cons,List.length_append,emit,List.length_cons,gate_count,
      List.length_cons,Nat.mul_succ]
    omega

private theorem neg_holds (a : Nat → Bool) (l : Lit) :
    holds a (neg l) = !holds a l := by
  simp only [holds,neg]
  cases l.2 <;> cases a l.1 <;> rfl

private def decode (a : Nat → Bool) (i : Nat) : Bool := Bool.xor (a (2*i+2)) (a 0)

private theorem original_zero (a : Nat → Bool) (l : Lit) (bad : holds (decode a) l = false) :
    holds a (original l) = holds a zero := by
  simp only [holds,decode,original,zero] at bad ⊢
  cases e : l.2 <;> cases d : a (2*l.1+2) <;> cases z : a 0 <;> simp_all

private theorem forced (a : Nat → Bool) (ts : CNF) (c : List Lit)
    (ok : ∀ t ∈ gates ts c, mixed a t) (bad : c.any (holds (decode a)) = false) :
    holds a (bit ts c) = holds a zero := by
  induction c with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.any_cons,Bool.or_eq_false_iff] at bad
    rw [gates] at ok
    have tl := ih (fun t m => ok _ (List.mem_cons_of_mem _ m)) bad.2
    have hd := ok _ List.mem_cons_self
    simp only [mixed,original_zero a x bad.1,tl,neg_holds] at hd
    cases h : holds a (bit ts (x::xs)) <;> cases e : holds a zero <;> simp_all

private theorem sound (f : CNF) : NaeSat (encode f) → Sat f := by
  rintro ⟨a,ok⟩
  refine ⟨decode a,?_⟩
  intro c hc
  have good (t) (m : t ∈ emit (f.flatMap tails) c) :=
    ok t (List.mem_flatMap.mpr ⟨c,hc,m⟩)
  cases h : c.any (holds (decode a)) with
  | true => rfl
  | false =>
    have eq := forced a (f.flatMap tails) c (fun t m => good _ (List.mem_cons_of_mem _ m)) h
    exact False.elim (good _ List.mem_cons_self ⟨rfl,eq.symm⟩)

private theorem at_index {c : List Lit} {ts : CNF} (mem : c ∈ ts) :
    ts[ts.idxOf c]? = some c := by
  induction ts with
  | nil => contradiction
  | cons d ds ih =>
    by_cases h : d = c
    · subst d
      rw [List.idxOf_cons_self]
      rfl
    · have m := (List.mem_cons.mp mem).resolve_left (Ne.symm h)
      have neq : (d == c) = false := by simpa using h
      simp [List.idxOf_cons,neq,ih m]

private def assign (ts : CNF) (a : Nat → Bool) (i : Nat) : Bool :=
  if i = 0 then false else
  if i % 2 = 0 then a ((i-2)/2)
  else (ts[i/2]?.getD []).any (holds a)

private theorem real (ts : CNF) (a : Nat → Bool) (x : Lit) :
    holds (assign ts a) (original x) = holds a x := by
  simp only [holds,original,assign,if_neg (show 2*x.1+2 ≠ 0 by omega),
    if_pos (show (2*x.1+2) % 2 = 0 by omega),show (2*x.1+2-2)/2 = x.1 by omega]

private theorem value (ts : CNF) (a : Nat → Bool) (c : List Lit) (m : tails c ⊆ ts) :
    holds (assign ts a) (bit ts c) = c.any (holds a) := by
  cases c with
  | nil => rfl
  | cons x xs =>
    have h := at_index (show x::xs ∈ ts from m List.mem_cons_self)
    let j := ts.idxOf (x::xs)
    change (assign ts a (2*j+1) == true) = _
    rw [assign, if_neg (show 2*j+1 ≠ 0 by omega),
      if_neg (show ¬ (2*j+1) % 2 = 0 by omega),show (2*j+1)/2 = j by omega]
    simp [j,h]

private theorem allowed (a : Nat → Bool) (ts : CNF) (c : List Lit) (m : tails c ⊆ ts) :
    ∀ t ∈ gates ts c, mixed (assign ts a) t := by
  induction c with
  | nil => simp [gates]
  | cons x xs ih =>
    have mt : tails xs ⊆ ts := fun _ h => m (List.mem_cons_of_mem _ h)
    intro t ht
    rcases List.mem_cons.mp ht with rfl|rest
    · simp only [mixed,neg_holds,real,value ts a _ m,value ts a _ mt,List.any_cons]
      cases holds a x <;> cases xs.any (holds a) <;> decide
    · exact ih mt t rest

private theorem complete (f : CNF) : Sat f → NaeSat (encode f) := by
  rintro ⟨a,ok⟩
  let ts := f.flatMap tails
  refine ⟨assign ts a,?_⟩
  intro t ht
  obtain ⟨c,hc,mem⟩ := List.mem_flatMap.mp ht
  have m : tails c ⊆ ts := fun _ h => List.mem_flatMap.mpr ⟨c,hc,h⟩
  rcases List.mem_cons.mp mem with rfl|rest
  · have z : holds (assign ts a) zero = false := rfl
    change mixed (assign ts a) (zero,zero,bit ts c)
    simp [mixed,z,value ts a c m,ok c hc]
  · exact allowed a ts c m t rest

theorem encode_iff (f : CNF) : NaeSat (encode f) ↔ Sat f :=
  ⟨sound f,complete f⟩

#print axioms encode_length
#print axioms encode_iff
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.SingleSAT
