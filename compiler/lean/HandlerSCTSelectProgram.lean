import HandlerSCTSelectEncoding

/-! Uniform polynomial transductions on indexed families. The index only
specifies a promise, and is never available to the program. -/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Machine
open SingleTime

variable {I J : Type} {x y z : I → Bits}

def Can (x y : I → Bits) : Prop :=
  ∃ c : Code, ∃ p : Poly, ∀ i, ∃ t, Run c (x i) (y i) t ∧ t ≤ p.atN (x i).length

def Small (x : I → Bits) (m : I → Nat) : Prop :=
  ∃ p : Poly, ∀ i, m i ≤ p.atN (x i).length

variable {m n : I → Nat}

theorem Small.add (a : Small x m) (b : Small x n) : Small x (fun i => m i + n i) := by
  obtain ⟨p,h⟩ := a
  obtain ⟨q,g⟩ := b
  exact ⟨.add p q,fun i => Nat.add_le_add (h i) (g i)⟩

theorem Small.mul (a : Small x m) (b : Small x n) : Small x (fun i => m i * n i) := by
  obtain ⟨p,h⟩ := a
  obtain ⟨q,g⟩ := b
  exact ⟨.mul p q,fun i => Nat.mul_le_mul (h i) (g i)⟩

theorem Small.mono (a : Small x m) (e : ∀ i, n i ≤ m i) : Small x n :=
  a.imp fun _ h i => Nat.le_trans (e i) (h i)

theorem Small.const (x : I → Bits) (c : Nat) : Small x (fun _ => c) :=
  ⟨.num c,fun _ => Nat.le_refl _⟩

theorem Small.id (x : I → Bits) : Small x (fun i => (x i).length) :=
  ⟨.arg,fun _ => Nat.le_refl _⟩

theorem Small.reindex (a : Small x m) (f : J → I) :
    Small (fun i => x (f i)) (fun i => m (f i)) := a.imp fun _ h i => h (f i)

theorem Small.comp (a : Small x (fun i => (y i).length)) (b : Small y n) : Small x n := by
  obtain ⟨p,h⟩ := a
  obtain ⟨q,g⟩ := b
  exact ⟨.comp q p,fun i => Nat.le_trans (g i) (q.mono (h i))⟩

theorem Can.size (a : Can x y) : Small x (fun i => (y i).length) := by
  obtain ⟨c,p,h⟩ := a
  refine ⟨.add .arg p,fun i => ?_⟩
  obtain ⟨t,r,le⟩ := h i
  exact Nat.le_trans (SelectFlag.output_size r) (Nat.add_le_add_left le _)

theorem Can.reindex (a : Can x y) (f : J → I) :
    Can (fun i => x (f i)) (fun i => y (f i)) := by
  obtain ⟨c,p,h⟩ := a
  exact ⟨c,p,fun i => h (f i)⟩

theorem Can.eq (a : Can x y) (e : ∀ i, y i = z i) : Can x z := funext e ▸ a

theorem Can.id (x : I → Bits) : Can x x :=
  ⟨.skip,.num 1,fun _ => ⟨_,.skip,Nat.le_refl _⟩⟩


theorem Can.thenDo (a : Can x y) (b : Can y z) : Can x z := by
  obtain ⟨l,np⟩ := a.size
  obtain ⟨c,p,h⟩ := a
  obtain ⟨d,q,g⟩ := b
  refine ⟨.seq c d,.add (.add p (.comp q l)) (.num 1),fun i => ?_⟩
  obtain ⟨t,r,le⟩ := h i
  obtain ⟨u,s,lt⟩ := g i
  exact ⟨_,.seq r s,Nat.add_le_add_right (Nat.add_le_add le
    (Nat.le_trans lt (q.mono (np i)))) 1⟩

theorem pushing (a : Bits) (b : Bool) : Run (.push 0 b) a (b::a) 1 := by
  have e := Exec.push (m := SingleTime.start a) (i := 0) (b := b)
  rw [show put (SingleTime.start a) 0 (b :: SingleTime.start a 0) = SingleTime.start (b::a) by funext i; cases i <;> rfl] at e
  exact e

theorem popping (a : Bits) : Run (.pop 0) a a.tail 1 := by
  have e := Exec.pop (m := SingleTime.start a) (i := 0)
  rw [show put (SingleTime.start a) 0 (SingleTime.start a 0).tail = SingleTime.start a.tail by funext i; cases i <;> rfl] at e
  exact e

theorem Can.push (a : Can x y) (b : Bool) : Can x (fun i => b :: y i) :=
  a.thenDo ⟨.push 0 b,.num 1,fun _ => ⟨_,pushing _ _,Nat.le_refl _⟩⟩

theorem Can.pop (a : Can x y) : Can x (fun i => (y i).tail) :=
  a.thenDo ⟨.pop 0,.num 1,fun _ => ⟨_,popping _,Nat.le_refl _⟩⟩

theorem Can.const (x : I → Bits) (bs : Bits) : Can x (fun _ => bs) := by
  induction bs with
  | nil => exact ⟨_,.add (.mul (.num 2) .arg) (.num 1),fun i =>
      ⟨_,SelectBits.clear_run (x i),Nat.le_refl _⟩⟩
  | cons b bs ih => exact ih.push b

theorem Can.test (b : Option Bool)
    (yes : Can (fun i : {i // (x i).head? = b} => x i) (fun i => z i))
    (no : Can (fun i : {i // (x i).head? ≠ b} => x i) (fun i => z i)) :
    Can x z := by
  obtain ⟨c,p,h⟩ := yes
  obtain ⟨d,q,g⟩ := no
  refine ⟨.branch 0 b c d,.add (.add p q) (.num 1),fun i => ?_⟩
  by_cases e : (x i).head? = b
  · obtain ⟨t,r,le⟩ := h ⟨i,e⟩
    exact ⟨_,.yes e r,Nat.add_le_add_right (Nat.le_trans le (Nat.le_add_right _ _)) _⟩
  obtain ⟨t,r,le⟩ := g ⟨i,e⟩
  exact ⟨_,.no e r,Nat.add_le_add_right (Nat.le_trans le (Nat.le_add_left _ _)) _⟩


/-- A derivation for a loop using a bit at the top of stack zero.
A true bit requests another iteration. The final false bit is popped. -/
def cycle (c : Code) := Code.seq (.push 0 true)
  (.seq (.loop 0 (some false) (.seq (.pop 0) c)) (.pop 0))

inductive Path {S : Type} (step : S → Bits) (source : S → Bits) :
    Bits → Bits → Nat → Nat → Prop
  | done (i : S) (e : step i = false::out) (b : (source i).length ≤ cap) :
      Path step source (source i) out 1 cap
  | more {n : Nat} (i : S) (e : step i = true::mid) (b : (source i).length ≤ cap)
      (tail : Path step source mid out n cap) : Path step source (source i) out (n+1) cap

private theorem loop_run {s a b : Bits} {cap n : Nat} {step source : J → Bits}
    {c : Code} {p : Poly} (prog : ∀ j, ∃ t, Run c (source j) (step j) t ∧
      t ≤ p.atN (source j).length) (h : Path step source a b n cap) (e : s = true::a) :
    ∃ t, Run (.loop 0 (some false) (.seq (.pop 0) c)) s (false::b) t ∧
      t ≤ n * (p.atN cap + 3) + 1 := by
  subst s
  induction h with
  | done i eq le =>
    obtain ⟨t,r,v⟩ := prog i
    rw [eq] at r
    have := Nat.le_trans v (p.mono le)
    refine ⟨_,.more (by simp [SingleTime.start,put]) (.seq (popping (true::source i)) r)
      (.stop rfl),?_⟩
    omega
  | more i eq le tail ih =>
    obtain ⟨t,r,v⟩ := prog i
    obtain ⟨u,run,lim⟩ := ih
    rw [eq] at r
    have := Nat.le_trans v (p.mono le)
    refine ⟨_,.more (by simp [SingleTime.start,put]) (.seq (popping (true::source i)) r) run,?_⟩
    rw [Nat.succ_mul]; omega

theorem Can.loop {step source : J → Bits} (a : Can source step)
    (len : Small x m) (size : Small x n) (go : ∀ i, Path step source (x i) (y i) (m i) (n i)) :
    Can x y := by
  obtain ⟨c,p,prog⟩ := a
  obtain ⟨u,hu⟩ := len
  obtain ⟨v,hv⟩ := size
  refine ⟨cycle c,.add (.mul u (.add (.comp p v) (.num 3))) (.num 5),fun i => ?_⟩
  obtain ⟨t,r,le⟩ := loop_run prog (go i) rfl
  refine ⟨_,.seq (pushing _ _) (.seq r (popping (false::y i))),?_⟩
  have lim := Nat.mul_le_mul (hu i) (Nat.add_le_add_right (p.mono (hv i)) 3)
  simp only [Poly.atN]
  omega

end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Machine
