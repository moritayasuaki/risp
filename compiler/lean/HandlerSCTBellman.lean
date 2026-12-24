import HandlerSCTBellmanPick
import HandlerSCTCut
import HandlerSCTBellmanWidth

/-!
Two adjacent layers of prefix minima suffice. A missing key denotes
the input order. Even a strict improvement over that order need not be
saved when the residual lower bound rules out beating the incumbent.
All tables have a hard limit. An incomplete layer never yields an answer.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Bellman

open Sparse (price)

structure State where
  table : Sparse.Table := {}
  visits : Nat := 0
  /-- Peak test references in the keys of one layer. The values use as many. -/
  peak : Nat := 0
  overflow : Bool := false

def step (ds : List BDD) (cap limit : Nat) (prior : Sparse.Table)
    (ys rest : List Var) (s : State) : State :=
  if s.overflow then s else
    let a := {s with visits := s.visits+1}
    let z := pick ds prior ys
    let c := price ds z
    if c < price ds ys ∧ c + Frontier.bound ds z rest c cap < cap then
      if ys.length * (s.table.size+1) ≤ limit ∨ ys ∈ s.table then
        let t := s.table.insert ys z
        {a with table := t, peak := max a.peak (ys.length * t.size)}
      else {a with overflow := true}
    else a

/-- A sufficient, order-independent condition on the input at a given
rank. The cheaper order and the remaining tests need not be optimal. -/
def Competitive (ds : List BDD) (xs : List Var) (cap : Nat) (ys : List Var) : Prop :=
  ∃ z rest, List.Perm z ys ∧ (ys ++ rest).Perm xs ∧ price ds z < price ds ys ∧
    price ds z + Frontier.bound ds z rest (price ds z) cap < cap

def Fits (ds : List BDD) (xs : List Var) (cap limit : Nat) : Prop :=
  ∀ k, k ≤ xs.length → ∃ keys : List (List Var), k * keys.length ≤ limit ∧
    ∀ ys, ys.Sublist xs → ys.length = k → Competitive ds xs cap ys → ys ∈ keys

variable {ds : List BDD} {xs ys rest : List Var} {cap limit k : Nat}
  {s : State} {t : Sparse.Table}

/-- A cap large enough for the middle rank suffices even if every
sublist is competitive. This is smaller than paying for all ranks. -/
theorem fits_middle (bound : xs.length * Space.choices (xs.length-1) ((xs.length-1)/2) ≤ limit) :
    Fits ds xs cap limit := by
  intro k le
  obtain ⟨keys,size,all⟩ := level_keys xs k le
  exact ⟨keys,Nat.le_trans (Nat.mul_le_mul_left _ size) (Nat.le_trans (key_width ..) bound),fun ys sub len _ => all ys sub len⟩

structure Safe (ds : List BDD) (xs : List Var) (cap limit k : Nat) (s : State) : Prop where
  size : k * s.table.size ≤ s.peak
  peak : s.peak ≤ limit
  fits : Fits ds xs cap limit → s.overflow = false
  stored : ∀ ys ∈ s.table, ys.Sublist xs ∧ ys.length = k ∧ Competitive ds xs cap ys ∧
    (read s.table ys).Perm ys ∧ price ds (read s.table ys) < price ds ys

private def Covered (ds : List BDD) (xs : List Var) (cap : Nat)
    (ys : List Var) (s : State) : Prop :=
  s.overflow = false → ∀ u tail, List.Perm u ys → (u ++ tail).Perm xs →
    problem.cost ds (u ++ tail) < cap → price ds (read s.table ys) ≤ price ds u

private theorem room (safe : Safe ds xs cap limit k s) (sub : ys.Sublist xs)
    (len : ys.length = k) (comp : Competitive ds xs cap ys) (fit : Fits ds xs cap limit) :
    ys.length * (s.table.size+1) ≤ limit ∨ ys ∈ s.table := by
  by_cases mem : ys ∈ s.table
  · exact .inr mem
  obtain ⟨keys,le,all⟩ := fit k (len ▸ sub.length_le)
  have nd := List.nodup_cons.mpr ⟨mt Std.HashMap.mem_keys.mp mem,s.table.nodup_keys⟩
  have incl : ys :: s.table.keys ⊆ keys := by
    rw [List.cons_subset]
    refine ⟨all _ sub len comp,?_⟩
    intro zs hz
    obtain ⟨sub',len',c,_⟩ := safe.stored zs (Std.HashMap.mem_keys.mp hz)
    exact all zs sub' len' c
  have bound := size_le nd incl
  rw [List.length_cons,Std.HashMap.length_keys] at bound
  rw [len]
  exact .inl (Nat.le_trans (Nat.mul_le_mul_left _ bound) le)

private theorem competitive_of_gain (h : Live ds xs) (hc : cap ≤ count ds)
    (full : (ys ++ rest).Perm xs) {z u tail : List Var} (p : z.Perm ys)
    (pu : u.Perm ys) (all : (u ++ tail).Perm xs)
    (win : problem.cost ds (u ++ tail) < cap) (cheap : price ds z ≤ price ds u) :
    price ds z + Frontier.bound ds z rest (price ds z) cap < cap := by
  have pt : tail.Perm rest := (List.perm_append_left_iff ys).mp
    (((pu.symm.append_right tail).trans all).trans full.symm)
  have lower := Frontier.lower h ((p.append_right rest).trans full) pt cap
  have same := Space.suffix_cost (h.perm all) (p.trans pu.symm) tail
  rw [Space.cost_append,same] at lower
  rw [Space.cost_append] at win
  simp only [price,Sparse.capped_eq] at cheap
  omega

private theorem advance (h : Live ds xs) (hc : cap ≤ count ds) (g : Good ds xs cap k t)
    (sub : ys.Sublist xs) (len : ys.length = k+1) (full : (ys ++ rest).Perm xs)
    (safe : Safe ds xs cap limit (k+1) s) :
    let a := step ds cap limit t ys rest s
    Safe ds xs cap limit (k+1) a ∧ Covered ds xs cap ys a ∧
      ∀ zs, Covered ds xs cap zs s → Covered ds xs cap zs a := by
  obtain ⟨perm,le⟩ := pick_spec h g sub len
  simp only [step]
  split
  · rename_i done
    exact ⟨safe,by simp [Covered,done],fun _ q => q⟩
  split
  · rename_i improve
    have comp : Competitive ds xs cap ys := ⟨_,_,perm,full,improve⟩
    split
    · rename_i space
      have small : ys.length * (s.table.insert ys (pick ds t ys)).size ≤ limit := by
        rw [Std.HashMap.size_insert]
        split
        · rw [len]
          exact Nat.le_trans safe.size safe.peak
        · exact space.resolve_right (by assumption)
      have hit : read (s.table.insert ys (pick ds t ys)) ys = pick ds t ys := by
        simp [read]
      have old : ∀ zs, ys ≠ zs → read (s.table.insert ys (pick ds t ys)) zs = read s.table zs :=
        fun zs ne => by simp [read,Std.HashMap.getElem?_insert,ne]
      refine ⟨⟨by dsimp only; rw [len]; exact Nat.le_max_right ..,Nat.max_le.mpr ⟨safe.peak,small⟩,safe.fits,?_⟩,?_,?_⟩
      · intro zs mem
        dsimp only at mem ⊢
        by_cases eq : ys = zs
        · subst zs
          rw [hit]
          exact ⟨sub,len,comp,perm,improve.1⟩
        rw [old zs eq]
        exact safe.stored zs ((Std.HashMap.mem_insert.mp mem).resolve_left
          (fun e => eq (beq_iff_eq.mp e)))
      · simp only [Covered,hit]
        exact fun _ => le
      · intro zs q
        by_cases eq : ys = zs
        · subst zs
          simp only [Covered,hit]
          exact fun _ => le
        simpa only [Covered,old zs eq] using q
    · rename_i fullTable
      exact ⟨⟨safe.size,safe.peak,fun fit => (fullTable (room safe sub len comp fit)).elim,
        safe.stored⟩,by simp [Covered],fun _ _ => by simp [Covered]⟩
  · rename_i no
    refine ⟨⟨safe.size,safe.peak,safe.fits,safe.stored⟩,?_,fun _ q => q⟩
    intro _ u tail pu all win
    have cheap := le u tail pu all win
    have pass := competitive_of_gain h hc full perm pu all win cheap
    have orig := Nat.le_of_not_gt (fun lt => no ⟨lt,pass⟩)
    apply Nat.le_trans _ (Nat.le_trans orig cheap)
    by_cases mem : ys ∈ s.table
    · exact Nat.le_of_lt (safe.stored ys mem).2.2.2.2
    · simp [read,Std.HashMap.getElem?_eq_none mem]

/-- The layer under construction starts with no entries and reads
only the immediately preceding table. No forest is retained per key. -/
def layers (ds : List BDD) (xs : List Var) (cap limit : Nat) : Nat → State
  | 0 => {}
  | k+1 =>
    let prev := layers ds xs cap limit k
    let a := {prev with table := {}}
    if prev.overflow then a else
      streamUntil xs (k+1) (xs.length-(k+1)) (step ds cap limit prev.table) a State.overflow

def run (ds : List BDD) (xs : List Var) (cap limit : Nat) : State :=
  layers ds xs cap limit xs.length

private theorem stops (ds : List BDD) (cap limit : Nat) (t : Sparse.Table) :
    ∀ ys rest s, State.overflow s = true → step ds cap limit t ys rest s = s := by
  intro ys rest s halt
  simp [step,halt]

theorem layers_spec (h : Live ds xs) (hc : cap ≤ count ds) (limit : Nat) (le : k ≤ xs.length) :
    let a := layers ds xs cap limit k
    Safe ds xs cap limit k a ∧ (a.overflow = false → Good ds xs cap k a.table) := by
  induction k with
  | zero =>
    exact ⟨⟨by simp [layers], Nat.zero_le _,fun _ => rfl,by simp [layers]⟩,fun _ => initial ..⟩
  | succ k ih =>
    obtain ⟨prev,ok⟩ := ih (by omega)
    let a := layers ds xs cap limit k
    have start : Safe ds xs cap limit (k+1) {a with table := {}} :=
      ⟨by simp,prev.peak,prev.fits,by simp⟩
    rw [layers]
    dsimp only
    split
    · rename_i over
      exact ⟨start,by simp [over]⟩
    rename_i running
    have g := ok (Bool.eq_false_iff.mpr running)
    rw [streamUntil_eq _ _ _ _ _ _ (stops ds cap limit _)]
    obtain ⟨safe,_,all⟩ := level_spec xs (k+1) le (step ds cap limit a.table) _
      (Safe ds xs cap limit (k+1)) (Covered ds xs cap) start
      (fun _ _ sub len full _ good => advance h hc g sub len full good)
    refine ⟨safe,fun done => ⟨?_,fun ys sub len => all ys sub len done⟩⟩
    intro ys _ _
    generalize eq : Space.stream _ _ _ _ _ = out at safe ⊢
    by_cases mem : ys ∈ out.table
    · exact (safe.stored ys mem).2.2.2.1
    · simp [read,Std.HashMap.getElem?_eq_none mem]

/-- Each of the two tables holds at most limit test references in keys
and as many in values. This includes the overflowing layer. -/
theorem storage (h : Live ds xs) (hc : cap ≤ count ds) (limit : Nat) (le : k ≤ xs.length) :
    let a := layers ds xs cap limit k
    k * a.table.size ≤ a.peak ∧ a.peak ≤ limit ∧
      ∀ key ∈ a.table, key.length = k ∧ (read a.table key).length = k := by
  have safe := (layers_spec h hc limit le).1
  refine ⟨safe.size,safe.peak,?_⟩
  intro key mem
  obtain ⟨_,len,_,p,_⟩ := safe.stored key mem
  exact ⟨len,p.length_eq.trans len⟩

theorem visits_bound (ds : List BDD) (xs : List Var) (cap limit : Nat) :
    (run ds xs cap limit).visits + 1 ≤ 2^xs.length := by
  rw [← Nat.zero_add (2^xs.length)]
  apply levels_bound xs.length (fun k => (layers ds xs cap limit k).visits)
  intro k le
  rw [layers]
  split
  · exact Nat.le_add_right ..
  rw [streamUntil_eq _ _ _ _ _ _ (stops ds cap limit _)]
  refine level_bound xs _ le _ _ State.visits ?_
  intro ys rest s
  simp only [step]
  split
  · exact Nat.le_add_right ..
  split
  · split <;> exact Nat.le_refl _
  · exact Nat.le_refl _

def answer (ds : List BDD) (xs : List Var) (b : Cut.Choice) (s : State) : Option Space.Result :=
  if s.overflow then none else
    let z := read s.table xs
    let c := price ds z
    if c < b.cost then some ⟨z,c,0,0⟩ else some ⟨b.order,b.cost,0,0⟩

variable {b : Cut.Choice}

theorem complete (h : Live ds xs) (valid : Cut.Valid ds xs b)
    (fit : Fits ds xs b.cost limit) :
    (answer ds xs b (run ds xs b.cost limit)).isSome = true := by
  have ok := (layers_spec h valid.cap limit (Nat.le_refl _)).1.fits fit
  simp only [answer,run,ok,Bool.false_eq_true,if_false]
  split <;> rfl

theorem optimal (h : Live ds xs) (valid : Cut.Valid ds xs b)
    {a : Space.Result} (found : answer ds xs b (run ds xs b.cost limit) = some a) :
    a.order.Perm xs ∧ a.cost = problem.cost ds a.order ∧
      (∀ ys, ys.Perm xs → a.cost ≤ problem.cost ds ys) ∧ a.work = 0 ∧ a.peak = 0 := by
  simp only [answer] at found
  split at found
  · contradiction
  rename_i ok
  have g := (layers_spec h valid.cap limit (Nat.le_refl _)).2 (Bool.eq_false_iff.mpr ok)
  let z := read (run ds xs b.cost limit).table xs
  have perm : z.Perm xs := g.perm _ (.refl xs) rfl
  have best (ys : List Var) (p : ys.Perm xs) (win : problem.cost ds ys < b.cost) :
      price ds z ≤ problem.cost ds ys := by
    refine Nat.le_trans (g.le xs (.refl xs) rfl ys [] p (by simpa using p) (by simpa using win)) ?_
    rw [price,Sparse.capped_eq]
    exact Nat.min_le_right ..
  have cap := valid.cap
  split at found
  · rename_i lt
    obtain rfl := Option.some.inj found
    change price ds z < b.cost at lt
    refine ⟨perm,?_,?_,rfl,rfl⟩
    · change price ds z = problem.cost ds z
      rw [price,Sparse.capped_eq] at lt ⊢
      omega
    · intro ys p
      change price ds z ≤ problem.cost ds ys
      by_cases win : problem.cost ds ys < b.cost
      · exact best ys p win
      · omega
  · rename_i ge
    obtain rfl := Option.some.inj found
    exact ⟨valid.perm,valid.cost,fun ys p => Nat.le_of_not_gt fun win =>
      ge (Nat.lt_of_le_of_lt (best ys p win) win),rfl,rfl⟩

#print axioms fits_middle
#print axioms layers_spec
#print axioms storage
#print axioms visits_bound
#print axioms complete
#print axioms optimal
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Bellman
