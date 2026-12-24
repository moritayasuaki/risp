import HandlerSCTSelectAlgebra

/-! Unary arithmetic with bounded intermediate strings. -/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Machine
open SingleTime
variable {I : Type} {x : I → Bits} {f g : I → Nat}

instance : Wire Int := ⟨fun z => decide (z < 0) :: bits z.natAbs⟩

theorem bits_length_int_eq (z : Int) : (bits z).length = z.natAbs + 1 := by
  change (decide (z < 0)::bits z.natAbs).length = _
  simp

theorem bits_length_int (z : Int) : (bits z).length ≤ z.natAbs + 1 :=
  Nat.le_of_eq (bits_length_int_eq z)

theorem Build.add (a : Build x f) (b : Build x g) : Build x (fun i => f i + g i) := by
  apply (a.raw.append b.raw).eq
  intro i
  change List.replicate (f i) true ++ List.replicate (g i) true = List.replicate (f i + g i) true
  induction f i with
  | zero => simp
  | succ n ih => rw [Nat.succ_add,List.replicate_succ,List.replicate_succ,List.cons_append,ih]

theorem Build.pred (a : Build x f) : Build x (fun i => f i - 1) := by
  apply a.raw.pop.eq
  intro i
  dsimp only
  cases f i with
  | zero => rfl
  | succ n =>
    change (List.replicate (n+1) true).tail = List.replicate n true
    rw [List.replicate_succ,List.tail_cons]

theorem Build.isZero (a : Build x f) : Build x (fun i => decide (f i = 0)) := by
  apply a.raw.empty.eq
  intro i
  dsimp only
  cases f i <;> rfl

variable {α : Type} [Wire α]

def iterate (op : α → α) : Nat → α → α
  | 0, a => a
  | n+1, a => iterate op n (op a)

private def step (op : α → α) (s : Nat × α) : Bits :=
  if s.1 = 0 then false::bits s.2 else true::bits (s.1-1,op s.2)

private theorem step_run (op : α → α) (run : Fast op) :
    Can (bits (α := Nat × α)) (step op) := by
  have s := Build.read (fun s : Nat × α => s)
  apply Can.flag (b := fun p : Nat × α => decide (p.1 = 0)) s.fst.isZero.raw
  · exact ((s.snd.raw.reindex Subtype.val).push false).eq fun i => by
      simp [step,of_decide_eq_true i.property]
  have more := s.fst.pred.pair (s.snd.mapFn run)
  exact ((more.raw.reindex Subtype.val).push true).eq fun i => by
    simp [step,of_decide_eq_false i.property]

theorem Build.iter {u : I → α} (a : Build x u) (b : Build x g) (op : α → α)
    (run : Fast op) (p : Poly)
    (le : ∀ i j, j ≤ g i → (bits (iterate op j (u i))).length ≤
      p.atN (bits (g i,u i)).length) :
    Build x (fun i => iterate op (g i) (u i)) := by
  let src := fun i => bits (g i,u i)
  let cap := fun i => 2*(src i).length + 1 + p.atN (src i).length
  have times : Small src (fun i => g i+1) := by
    refine ⟨.arg, fun i => ?_⟩
    simp only [Poly.atN,src,bits_pair,frame_length,bits_nat];omega
  have size : Small src cap := ⟨.add (.add (.mul (.num 2) .arg) (.num 1)) p,fun _ => Nat.le_refl _⟩
  apply (b.pair a).raw.thenDo
  apply Can.loop (step_run op run) times size
  intro i
  have next (j : Nat) (v : α) : iterate op j (op v) = op (iterate op j v) := by
    induction j generalizing v with
    | zero => rfl
    | succ j ih => exact ih _
  have walk (n j : Nat) (e : j+n=g i) :
      Path (step op) bits (bits (n,iterate op j (u i))) (bits (iterate op (g i) (u i)))
        (n+1) (cap i) := by
    induction n generalizing j with
    | zero =>
      refine .done (0,iterate op j (u i)) ?_ ?_
      · simp [step,show j = g i by omega]
      have h := le i j (by omega)
      simp only [cap,src,bits_pair,frame_length,bits_nat] at h ⊢
      omega
    | succ n ih =>
      refine .more (n+1,iterate op j (u i)) ?_ ?_ (ih (j+1) (by omega))
      · simp [step,iterate,next]
      have h := le i j (by omega)
      simp only [cap,src,bits_pair,frame_length,bits_nat] at h ⊢
      omega
  exact walk (g i) 0 (by omega)

private theorem iter_pred (n m : Nat) : iterate (fun i : Nat => i-1) n m = m-n := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => rw [iterate,ih]; omega

theorem Build.sub (a : Build x f) (b : Build x g) : Build x (fun i => f i - g i) := by
  have e := a.iter b (fun i => i-1) (Build.read id).pred .arg (by
    intro i j _
    simp only [iter_pred,bits_pair,frame_length,bits_nat,Poly.atN]
    omega)
  exact e.eq fun i => iter_pred _ _

theorem Build.le (a : Build x f) (b : Build x g) :
    Build x (fun i => decide (f i ≤ g i)) :=
  (a.sub b).isZero.eq fun i => by simp [Nat.sub_eq_zero_iff_le]

theorem Build.lt (a : Build x f) (b : Build x g) :
    Build x (fun i => decide (f i < g i)) :=
  ((a.add (Build.const x 1)).le b).eq fun i => by simp [Nat.succ_le_iff]

theorem Build.natEq (a : Build x f) (b : Build x g) :
    Build x (fun i => f i == g i) := by
  apply ((a.le b).cond (b.le a) (Build.const x false)).eq
  intro i
  apply Bool.eq_iff_iff.mpr
  by_cases e : f i ≤ g i <;> simp [e] <;> omega

theorem Build.max (a : Build x f) (b : Build x g) :
    Build x (fun i => Max.max (f i) (g i)) :=
  ((a.le b).cond b a).eq fun i => by simp [Nat.max_def]

private def scale (p : Nat × Nat) := (p.1,p.2+p.1)

private theorem iter_scale (n m a : Nat) : iterate scale n (m,a) = (m,a+n*m) := by
  induction n generalizing a with
  | zero => simp [iterate]
  | succ n ih => rw [iterate,scale,ih,Nat.succ_mul];simp;omega

theorem Build.mul (a : Build x f) (b : Build x g) : Build x (fun i => f i * g i) := by
  have s := Build.read (fun x : Nat × Nat => x)
  have run : Fast scale := s.fst.pair (s.snd.add s.fst)
  have e := (a.pair (Build.const x (0 : Nat))).iter b scale run
    (.add .arg (.mul .arg .arg)) (by
      intro i j hj
      simp only [iter_scale,bits_pair,frame_length,bits_nat,Poly.atN,Nat.zero_add]
      have : j*f i ≤ (2*g i+1+(2*f i+1+0))*(2*g i+1+(2*f i+1+0)) :=
        Nat.mul_le_mul (by omega) (by omega)
      omega)
  exact e.snd.eq fun i => by simp [iter_scale,Nat.mul_comm]

variable {u v : I → Int}

theorem Build.ofNat (a : Build x f) : Build x (fun i => Int.ofNat (f i)) := by
  apply (a.raw.push false).eq
  intro i
  change false :: bits (f i) = decide (Int.ofNat (f i) < 0) :: bits (Int.ofNat (f i)).natAbs
  simp

theorem Build.negSucc (a : Build x f) : Build x (fun i => Int.negSucc (f i)) := by
  apply ((a.raw.push true).push true).eq
  intro i
  change true :: true :: bits (f i) =
    decide (Int.negSucc (f i) < 0) :: bits (Int.negSucc (f i)).natAbs
  have e : Int.negSucc (f i) < 0 := by omega
  rw [decide_eq_true e]
  change true :: true :: List.replicate (f i) true =
    true :: List.replicate (f i+1) true
  rw [List.replicate_succ]

theorem Build.abs (a : Build x u) : Build x (fun i => (u i).natAbs) :=
  a.raw.pop

theorem Build.negTest (a : Build x u) : Build x (fun i => decide (u i < 0)) := by
  apply a.raw.thenDo
  apply Can.test (some true)
  · exact (Can.const _ [true]).eq fun i => by
      have h : some (decide (u i < 0)) = some true := i.property
      exact congrArg (fun b => [b]) (Option.some.inj h).symm
  exact (Can.const _ [false]).eq fun i => by
    have h : some (decide (u i < 0)) ≠ some true := i.property
    simpa using h

theorem Build.posPart (a : Build x u) : Build x (fun i => (u i).toNat) :=
  (a.negTest.cond (Build.const x 0) a.abs).eq fun i => by simp;split <;> omega

theorem Build.negPart (a : Build x u) : Build x (fun i => (-(u i)).toNat) :=
  (a.negTest.cond a.abs (Build.const x 0)).eq fun i => by simp;split <;> omega

theorem Build.signed (a : Build x f) (b : Build x g) :
    Build x (fun i => (f i : Int) - (g i : Int)) := by
  apply Build.branch (a.lt b)
  · apply (((b.sub a).raw.reindex Subtype.val).push true).eq
    intro i
    let d := (f i : Int) - (g i : Int)
    have h := of_decide_eq_true i.property
    have sign : d < 0 := by unfold d;omega
    have size : d.natAbs = g i - f i := by unfold d;omega
    change true::bits (g i-f i) = decide (d < 0) :: bits d.natAbs
    rw [size,decide_eq_true sign]
  exact (((a.sub b).ofNat).reindex Subtype.val).eq fun i => by
    have h := of_decide_eq_false i.property
    simp only [Int.ofNat_eq_natCast]
    omega

theorem Build.intAdd (a : Build x u) (b : Build x v) :
    Build x (fun i => u i + v i) :=
  ((a.posPart.add b.posPart).signed (a.negPart.add b.negPart)).eq fun _ => by
    omega

theorem Build.intSub (a : Build x u) (b : Build x v) :
    Build x (fun i => u i - v i) :=
  ((a.posPart.add b.negPart).signed (a.negPart.add b.posPart)).eq fun _ => by
    omega

/-- Each reduction consumes an argument of at least two, strictly
decreases it and increments the answer. Extra iterations do nothing. -/
private def lower (cut : Nat → Nat) (s : Nat × Nat) :=
  if 2 ≤ s.1 then (cut s.1,s.2+1) else s

private theorem lower_size (cut : Nat → Nat) (sm : ∀ n, 2 ≤ n → cut n < n)
    (j n k : Nat) :
    (iterate (lower cut) j (n,k)).1 + (iterate (lower cut) j (n,k)).2 ≤ n+k := by
  induction j generalizing n k with
  | zero => exact Nat.le_refl _
  | succ j ih =>
    rw [iterate,lower]
    dsimp only
    by_cases test : 2 ≤ n
    · rw [if_pos test]
      have := sm n test
      exact Nat.le_trans (ih _ _) (by omega)
    rw [if_neg test]
    exact ih n k

private theorem lower_value (cut goal : Nat → Nat)
    (sm : ∀ n, 2 ≤ n → cut n < n)
    (recurrence : ∀ n, goal n = if 2 ≤ n then goal (cut n)+1 else 0)
    (j n k : Nat) (le : n ≤ j) : (iterate (lower cut) j (n,k)).2 = goal n + k := by
  induction j generalizing n k with
  | zero =>
    have e : n = 0 := by omega
    subst n;rw [recurrence];simp [iterate]
  | succ j ih =>
    rw [iterate,lower]
    dsimp only
    by_cases test : 2 ≤ n
    · rw [if_pos test,recurrence n,if_pos test,ih _ _ (by have := sm n test;omega)]
      omega
    rw [if_neg test]
    by_cases base : n ≤ j
    · exact ih _ _ base
    have n1 : n = 1 := by omega
    have j0 : j = 0 := by omega
    subst n;subst j;rw [recurrence];simp [iterate]

private theorem reduceNat (a : Build x f) (cut goal : Nat → Nat) (worker : Fast cut)
    (sm : ∀ n, 2 ≤ n → cut n < n)
    (recurrence : ∀ n, goal n = if 2 ≤ n then goal (cut n)+1 else 0) :
    Build x (fun i => goal (f i)) := by
  have s := Build.read (fun s : Nat × Nat => s)
  have next := (s.fst.mapFn worker).pair (s.snd.add (Build.const _ 1))
  have program : Fast (lower cut) := by
    apply (((Build.const _ 2).le s.fst).cond next s).eq
    intro p
    simp [lower]
  have result := (a.pair (Build.const _ (0 : Nat))).iter a (lower cut) program .arg (by
    intro i j _
    have le := lower_size cut sm j (f i) 0
    have sz (p : Nat × Nat) : (bits p).length = 2*p.1 + 1 + p.2 := by
      cases p; simp
    simp only [sz,bits_pair,bits_nat,frame_length,Poly.atN]
    omega)
  exact result.snd.eq fun i => lower_value cut goal sm recurrence (f i) (f i) 0 (Nat.le_refl _)

theorem Build.half (a : Build x f) : Build x (fun i => f i / 2) := by
  apply reduceNat a (fun n => n-2) (fun n => n/2) ((Build.read id).sub (Build.const _ 2))
  · intro n h;omega
  intro n;split <;> omega

theorem Build.log2 (a : Build x f) : Build x (fun i => (f i).log2) :=
  reduceNat a (fun n => n/2) Nat.log2 (Build.read id).half
    (fun _ _ => by omega) Nat.log2_def

omit [Wire α] in
theorem iterate_succ (op : α → α) (n : Nat) (s : α) :
    iterate op (n+1) s = op (iterate op n s) := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => exact ih _

private def previous (p : Nat × List Nat) := (p.1-1,(p.1-1)::p.2)

private theorem previous_val (n j : Nat) (bound : j ≤ n) :
    iterate previous j (n,[]) = (n-j,List.range' (n-j) j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iterate_succ,ih (by omega),previous,List.range'_succ]
    dsimp only
    rw [show n-j-1 = n-(j+1) by omega,show n-(j+1)+1 = n-j by omega]

theorem bits_range_size (n j : Nat) (bound : j ≤ n) :
    (bits (List.range' (n-j) j)).length ≤ (2*n+1)*j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [List.range'_succ,bits_cons,frame_length,bits_nat,Nat.mul_succ,
      show n-(j+1)+1 = n-j by omega]
    have := ih (by omega)
    omega

theorem Build.range (a : Build x f) : Build x (fun i => List.range (f i)) := by
  have s := Build.read (fun s : Nat × List Nat => s)
  have program : Fast previous := s.fst.pred.pair (s.fst.pred.cons s.snd)
  have e := (a.pair (Build.const x ([] : List Nat))).iter a previous program
    (.add .arg (.mul .arg .arg)) (by
      intro i j h
      rw [previous_val _ j h]
      simp only [bits_pair,bits_nil,List.length_nil,frame_length,bits_nat,Poly.atN]
      have le : (bits (List.range' (f i-j) j)).length ≤
          (2*f i+1+(2*f i+1+0))*(2*f i+1+(2*f i+1+0)) :=
        Nat.le_trans (bits_range_size _ _ h) (Nat.mul_le_mul (by omega) (by omega))
      omega)
  exact e.snd.eq fun i => by
    rw [previous_val _ _ (Nat.le_refl _),Nat.sub_self,List.range_eq_range']

variable {y z : I → Bits}

private theorem Can.firstBit (a : Can x y) :
    Can x (fun i => [(y i).headD false]) := by
  apply a.thenDo
  apply Can.test (some true)
  · exact (Can.const _ [true]).eq fun i => by
      have := i.property
      cases e : y i <;> simp [e] at this ⊢
      exact this
  exact (Can.const _ [false]).eq fun i => by
    have := i.property
    cases e : y i <;> simp [e] at this ⊢
    exact this

private theorem Can.choose {b : I → Bool} (a : Can x (fun i => [b i]))
    (t : Can x y) (e : Can x z) :
    Can x (fun i => if b i then y i else z i) := by
  apply Can.flag (b := b) a
  · exact (t.reindex Subtype.val).eq fun i => by simp [i.property]
  exact (e.reindex Subtype.val).eq fun i => by simp [i.property]

private def eqSource (p : Bits × Bits) := frame p.1 p.2

private def eqStep (p : Bits × Bits) : Bits :=
  if p.1.isEmpty then [false,p.2.isEmpty]
  else if p.2.isEmpty then [false,false]
  else if p.1.headD false == p.2.headD false then
    true :: frame p.1.tail p.2.tail
  else [false,false]

private theorem eq_run : Can eqSource eqStep := by
  have a : Can eqSource Prod.fst := Can.left (z := Prod.snd) (Can.id eqSource)
  have b : Can eqSource Prod.snd := Can.right (y := Prod.fst) (Can.id eqSource)
  have matchBit : Can eqSource (fun p => [p.1.headD false == p.2.headD false]) := by
    have opposite := b.firstBit.choose (Can.const _ [false]) (Can.const _ [true])
    exact (a.firstBit.choose b.firstBit opposite).eq fun p => by
      cases p.1.headD false <;> cases p.2.headD false <;> rfl
  have no := Can.const eqSource [false,false]
  exact a.empty.choose (b.empty.push false)
    (b.empty.choose no (matchBit.choose ((a.pop.pair b.pop).push true) no))

private def comparisons : Bits → Bits → Nat
  | a::as,b::bs => if a = b then comparisons as bs + 1 else 1
  | _,_ => 1

private theorem comparisons_le (a b : Bits) : comparisons a b ≤ a.length+1 := by
  induction a generalizing b with
  | nil => cases b <;> simp [comparisons]
  | cons x xs ih =>
    cases b with
    | nil => simp [comparisons]
    | cons y ys =>
      have := ih ys
      rw [comparisons,List.length_cons]
      split <;> omega

private theorem eq_path (a b : Bits) (cap : Nat) (le : (frame a b).length ≤ cap) :
    Path eqStep eqSource (frame a b) [a == b] (comparisons a b) cap := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact .done ([],[]) rfl le
    | cons y ys => exact .done ([],y::ys) rfl le
  | cons x xs ih =>
    cases b with
    | nil => exact .done (x::xs,[]) rfl le
    | cons y ys =>
      rw [comparisons]
      by_cases same : x = y
      · subst y
        have eq : (x::xs == x::ys) = (xs == ys) := by apply Bool.eq_iff_iff.mpr; simp
        rw [if_pos rfl,eq]
        exact .more (x::xs,x::ys) (by simp [eqStep]) le
          (ih ys (by simp only [frame_length,List.length_cons] at le ⊢;omega))
      have eq : (x::xs == y::ys) = false := by simp [same]
      rw [if_neg same,eq]
      exact .done (x::xs,y::ys) (by simp [eqStep,same]) le

/-- Compare arbitrary bit strings using a loop that removes two
matching heads per round and exits at the first mismatch. -/
theorem Can.equal (a : Can x y) (b : Can x z) :
    Can x (fun i => [y i == z i]) := by
  let src := fun i => frame (y i) (z i)
  have steps : Small src (fun i => comparisons (y i) (z i)) := by
    refine ⟨.arg,fun i => Nat.le_trans (comparisons_le _ _) ?_⟩
    simp only [Poly.atN,src,frame_length]
    omega
  apply (a.pair b).thenDo
  exact Can.loop eq_run steps (Small.id src) fun i => eq_path _ _ _ (Nat.le_refl _)

/-- Wire equality does not assume the wire is injective. -/
theorem Build.equal {h k : I → α} (a : Build x h) (b : Build x k) :
    Build x (fun i => bits (h i) == bits (k i)) :=
  a.raw.equal b.raw

theorem Build.equalBy [BEq α] [LawfulBEq α] {h k : I → α}
    (a : Build x h) (b : Build x k) (inj : ∀ u v : α, bits u = bits v → u = v) :
    Build x (fun i => h i == k i) := by
  exact (a.equal b).eq fun i => by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    exact ⟨inj _ _,congrArg bits⟩

#print axioms Build.iter
#print axioms Build.sub
#print axioms Build.mul
#print axioms Build.log2
#print axioms Build.range
#print axioms Build.intAdd
#print axioms Build.intSub
#print axioms Build.equal
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Machine
