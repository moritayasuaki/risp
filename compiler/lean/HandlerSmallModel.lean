import HandlerCompressionSize

/-!
Finite-state small-model argument for systems of word equations.
Canonical names are positions in the explicit system. At each step
either a shorter witness already suffices or the current canonical
system can be removed from the set of possible successors.
-/
namespace Risp.HandlerGroup.Recompress

/-- There are at most n atom positions, two tags, and one separator.
Include a spare symbol for the end of a shorter code. -/
def states (k n : Nat) : Nat := (2*n+2)^(n+2*k)

/-- Repeatedly expand a compressed solution, starting with empty images. -/
def bound : Nat → Nat → Nat
  | 0, _ => 0
  | d+1, c => c * (bound d c + 1)

private def support (s : System) := (sides s).flatten

private theorem in_support {s : System} {e : Seq × Seq} (mem : e ∈ s) :
    (∀ a ∈ e.1, a ∈ support s) ∧ (∀ a ∈ e.2, a ∈ support s) := by
  constructor
  · intro a ha
    exact List.mem_flatten.mpr ⟨e.1, List.mem_flatMap.mpr ⟨e,mem,by simp⟩, ha⟩
  · intro a ha
    exact List.mem_flatten.mpr ⟨e.2, List.mem_flatMap.mpr ⟨e,mem,by simp⟩, ha⟩

private theorem le_total {i : Nat} {xs : List Nat} (mem : i ∈ xs) : i ≤ xs.sum := by
  induction xs with
  | nil => contradiction
  | cons j xs ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | h
    · omega
    · exact Nat.le_trans (ih h) (Nat.le_add_left ..)

private theorem has_some {s : System} (sat : ∃ f, Models f s) : ∃ d, Has s d := by
  obtain ⟨f,hf⟩ := sat
  let g : Valuation := fun i => if .var i ∈ support s then f i else []
  have agree (xs : Seq) (sub : ∀ a ∈ xs, a ∈ support s) : eval g xs = eval f xs := by
    unfold eval
    rw [List.flatMap_def, List.flatMap_def]
    apply congrArg List.flatten
    refine List.map_congr_left fun x hx => ?_
    cases x with
    | lit => rfl
    | var i => simp [expand, g, sub _ hx]
  let weight := fun x => (expand f x).length
  refine ⟨((support s).map weight).sum, g, ?_, ?_⟩
  · intro e mem
    rw [agree _ (in_support mem).1, agree _ (in_support mem).2]
    exact hf e mem
  · intro i
    dsimp only [g]
    split
    · rename_i h
      exact le_total (i := weight (.var i)) (List.mem_map_of_mem h)
    · simp

private def rename (xs : Seq) (a : Atom) : Atom :=
  match a with
  | .lit _ => .lit (xs.idxOf a)
  | .var _ => .var (xs.idxOf a)

private def restore (xs : Seq) (i : Nat) : Nat :=
  match xs[i]? with
  | some (.lit a) | some (.var a) => a
  | none => 0

private theorem at_index {a : Atom} {xs : Seq} (h : a ∈ xs) : xs[xs.idxOf a]? = some a := by
  induction xs with
  | nil => contradiction
  | cons b xs ih =>
    by_cases eq : b = a
    · simp [eq]
    · have mem := (List.mem_cons.mp h).resolve_left (Ne.symm eq)
      simp [List.idxOf_cons, beq_eq_false_iff_ne.mpr eq, ih mem]

private def normal (s : System) : System :=
  let ρ := rename (support s)
  s.map fun p => (p.1.map ρ, p.2.map ρ)

private theorem normal_iff (s : System) (b : Nat) : Has (normal s) b ↔ Has s b := by
  let xs := support s
  let ρ := rename xs
  constructor
  · rintro ⟨f,sat,short⟩
    let g : Valuation := fun i => (f (xs.idxOf (.var i))).map (restore xs)
    have agree (u : Seq) (sub : ∀ a ∈ u, a ∈ xs) :
        eval g u = (eval f (u.map ρ)).map (restore xs) := by
      induction u with
      | nil => rfl
      | cons a u ih =>
        have hit := at_index (sub a (by simp))
        have tail := ih (fun p hp => sub p (by simp [hp]))
        simp only [eval, List.map_cons, List.flatMap_cons, List.map_append] at tail ⊢
        rw [tail]
        cases a with
        | lit i => simp [expand,ρ,rename,restore,hit]
        | var => rfl
    refine ⟨g,?_, fun i => by simpa [g] using short (xs.idxOf (.var i))⟩
    intro e mem
    rw [agree _ (in_support mem).1, agree _ (in_support mem).2]
    exact congrArg (List.map (restore xs)) (sat _ (List.mem_map_of_mem mem))
  · rintro ⟨f,sat,short⟩
    let lit := fun a => xs.idxOf (.lit a)
    let g : Valuation := fun i => (f (restore xs i)).map lit
    have agree (u : Seq) (sub : ∀ a ∈ u, a ∈ xs) :
        eval g (u.map ρ) = (eval f u).map lit := by
      induction u with
      | nil => rfl
      | cons a u ih =>
        have hit := at_index (sub a (by simp))
        have tail := ih (fun p hp => sub p (by simp [hp]))
        simp only [eval, List.map_cons, List.flatMap_cons, List.map_append] at tail ⊢
        rw [tail]
        cases a with
        | lit => rfl
        | var i => simp [expand,g,ρ,rename,restore,hit]
    refine ⟨g,?_, fun i => by simpa [g] using short (restore xs i)⟩
    intro e mem
    obtain ⟨e,here,rfl⟩ := List.mem_map.mp mem
    change eval g (e.1.map ρ) = eval g (e.2.map ρ)
    rw [agree _ (in_support here).1, agree _ (in_support here).2, sat e here]


private abbrev Code := List (Option Atom)

private def serialize : System → Code
  | [] => []
  | (x,y) :: tail => x.map some ++ none :: (y.map some ++ none :: serialize tail)

private theorem serial_length (s : System) :
    (serialize s).length = mass s + 2 * s.length := by
  induction s with
  | nil => rfl
  | cons e s ih =>
    simp only [mass,sides,List.flatMap_cons,List.cons_append,List.nil_append,
      List.map_cons,List.sum_cons,serialize,List.length_append,List.length_cons,
      List.length_map] at *
    omega

private theorem delim {x y : Seq} {u v : Code}
    (eq : x.map some ++ none :: u = y.map some ++ none :: v) :
    x = y ∧ u = v := by
  induction x generalizing y with
  | nil =>
    cases y <;> simp_all
  | cons a x ih =>
    cases y with
    | nil => simp at eq
    | cons b y =>
      simp only [List.map_cons, List.cons_append, List.cons.injEq, Option.some.injEq] at eq
      obtain ⟨rfl,rfl⟩ := ih eq.2
      simp [eq.1]

private theorem serial_inj {s t : System} (eq : serialize s = serialize t) : s = t := by
  have len := congrArg List.length eq
  rw [serial_length,serial_length] at len
  induction s generalizing t with
  | nil => cases t <;> simp_all [show mass [] = 0 from rfl]
  | cons e s ih =>
    cases t with
    | nil => simp [show mass [] = 0 from rfl] at len
    | cons f t =>
      rw [serialize,serialize] at eq
      obtain ⟨hx,h⟩ := delim eq
      obtain ⟨hy,h⟩ := delim h
      have lengths := congrArg List.length h
      rw [serial_length,serial_length] at lengths
      rw [Prod.ext hx hy, ih h lengths]

private theorem serial_mem {a : Atom} {s : System} (h : some a ∈ serialize s) :
    a ∈ support s := by
  induction s with
  | nil => contradiction
  | cons e s ih =>
    simp only [serialize,List.mem_append,List.mem_cons,Option.some.injEq,
      reduceCtorEq,false_or,List.mem_map] at h
    simp only [support,sides,List.flatMap_cons,List.cons_append,List.nil_append,
      List.flatten_cons,List.mem_append] at *
    rcases h with ⟨_,hx,rfl⟩ | ⟨_,hy,rfl⟩ | ht
    · exact .inl hx
    · exact .inr (.inl hy)
    · exact .inr (.inr (ih ht))

private def code (s : System) := serialize (normal s)

private theorem support_normal (s : System) :
    support (normal s) = (support s).map (rename (support s)) := by
  let ρ := rename (support s)
  suffices ∀ t : System, support (t.map fun p => (p.1.map ρ, p.2.map ρ)) =
      (support t).map ρ from this s
  intro t
  induction t with
  | nil => rfl
  | cons e t ih =>
    simp only [support,sides,List.map_cons,List.flatMap_cons,List.cons_append,List.nil_append,
      List.flatten_cons,List.map_append] at *
    rw [ih]

private def alphabet (n : Nat) : Code :=
  none :: ((List.range n).map (fun i => some (.var i)) ++ (List.range n).map (fun i => some (.lit i)))

private theorem code_alphabet {s : System} {n : Nat} (h : mass s ≤ n)
    (a : Option Atom) (ha : a ∈ code s) : a ∈ alphabet n := by
  cases a with
  | none => exact .head _
  | some a =>
    have mem := serial_mem ha
    rw [support_normal] at mem
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp mem
    have lt : (support s).idxOf x < n := Nat.lt_of_lt_of_le
      (List.idxOf_lt_length_of_mem hx) (by simpa only [support,mass,List.length_flatten] using h)
    cases x <;> simp [alphabet,rename,lt]

private theorem code_length {s : System} {k n : Nat} (ok : Fits k n s) :
    (code s).length ≤ n+2*k := by
  have len : mass (normal s) = mass s := by
    have eq := congrArg List.length (support_normal s)
    simpa only [support,mass,List.length_map,List.length_flatten] using eq
  rw [code,serial_length,len]
  have count : (normal s).length = s.length := List.length_map _
  rw [count]
  obtain ⟨a,_,b⟩ := ok
  omega


private def codes (letters : Code) : Nat → List Code
  | 0 => [[]]
  | m+1 => [] :: letters.flatMap fun a => (codes letters m).map (List.cons a)

private theorem codes_size (letters : Code) (m : Nat) :
    (codes letters m).length ≤ (letters.length+1)^m := by
  induction m with
  | zero => exact Nat.le_refl 1
  | succ m ih =>
    rw [codes, List.length_cons, List.length_flatMap]
    simp only [List.length_map, List.map_const', List.sum_replicate_nat,
      Nat.pow_succ, Nat.mul_add, Nat.mul_one]
    have pos : 0 < (letters.length+1)^m := Nat.pow_pos (Nat.succ_pos _)
    have le := Nat.mul_le_mul_left letters.length ih
    rw [Nat.mul_comm ((letters.length+1)^m) letters.length]
    omega

private theorem codes_cover {letters xs : Code} (h : ∀ a ∈ xs, a ∈ letters)
    {m : Nat} (size : xs.length ≤ m) : xs ∈ codes letters m := by
  induction m generalizing xs with
  | zero =>
    have eq := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero size)
    rw [eq]
    exact .head _
  | succ m ih =>
    cases xs with
    | nil => exact .head _
    | cons a xs =>
      rw [codes]
      apply List.mem_cons_of_mem
      refine List.mem_flatMap.mpr ⟨a,h a (by simp),List.mem_map_of_mem ?_⟩
      apply ih (fun x mem => h x (by simp [mem]))
      exact Nat.le_of_succ_le_succ size

private theorem same_model {x y : System} (same : code x = code y)
    {d : Nat} (sat : Has x d) : Has y d := by
  have h := (normal_iff x d).mpr sat
  rw [serial_inj same] at h
  exact (normal_iff y d).mp h

private theorem has_weaken {s : System} {a b : Nat} (h : Has s a) (le : a ≤ b) :
    Has s b := by
  obtain ⟨f,sat,short⟩ := h
  exact ⟨f,sat,fun i => Nat.le_trans (short i) le⟩

private theorem bound_mono {a b : Nat} (c : Nat) (le : a ≤ b) : bound a c ≤ bound b c := by
  induction b generalizing a with
  | zero => rw [Nat.eq_zero_of_le_zero le]; exact Nat.le_refl _
  | succ b ih =>
    cases a with
    | zero => exact Nat.zero_le _
    | succ a =>
      rw [bound,bound]
      exact Nat.mul_le_mul_left _ (Nat.succ_le_succ (ih (Nat.le_of_succ_le_succ le)))

/-- A shortest model strictly improves when we compress it. The removed
code cannot represent a shorter model in any later state, even if the
alphabet and variable names change. -/
private theorem pump {k n c : Nat} (step : Step k n c) {s : System}
    (size : Fits k n s) {d : Nat} (sat : Has s d) (remaining : List Code)
    (cover : ∀ u, Fits k n u → Has u d → code u ∈ remaining) :
    Has s (bound remaining.length c) := by
  induction d generalizing s remaining with
  | zero => exact has_weaken sat (Nat.zero_le _)
  | succ d ih =>
    by_cases shorter : Has s d
    · exact ih size shorter remaining fun u fit sol =>
        cover u fit (has_weaken sol (Nat.le_succ _))
    obtain ⟨t,fit,sol,lift⟩ := step s size d sat
    let rest := remaining.filter (· != code s)
    have shrunk : rest.length < remaining.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨code s,cover s size sat,by simp⟩
    have retained (u) (ok : Fits k n u) (sm : Has u d) : code u ∈ rest := by
      apply List.mem_filter.mpr
      exact ⟨cover u ok (has_weaken sm (Nat.le_succ _)),
        bne_iff_ne.mpr (fun same => shorter (same_model same sm))⟩
    have reduced := ih fit sol rest retained
    exact has_weaken (lift _ reduced) (bound_mono c (a := rest.length + 1) shrunk)

theorem small_model {k n factor : Nat} (step : Step k n factor) {s : System}
    (size : Fits k n s) (sat : ∃ f, Models f s) : Has s (bound (states k n) factor) := by
  obtain ⟨d,h⟩ := has_some sat
  have cover := pump step size h (codes (alphabet n) (n+2*k))
    (fun _ ok _ => codes_cover (code_alphabet ok.2.2) (code_length ok))
  have len : (alphabet n).length + 1 = 2*n+2 := by
    simp only [alphabet,List.length_cons,List.length_append,List.length_map,List.length_range]
    omega
  have maxCodes := codes_size (alphabet n) (n+2*k)
  rw [len] at maxCodes
  exact has_weaken cover (bound_mono factor maxCodes)

#print axioms small_model

end Risp.HandlerGroup.Recompress
