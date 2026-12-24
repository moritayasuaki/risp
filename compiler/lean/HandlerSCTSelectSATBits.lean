import HandlerSCTSelectBits

/-!
CNF has a self-delimiting list of clauses, each a self-delimiting list
of signed unary indices. The framing program turns a single computed
result into the batch format expected by SingleTime.Decide.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.SelectBits
open SingleSAT SingleTime

def lit (l : Lit) (s : Bits) := l.2 :: num l.1 s
private def readLit : Bits → Lit × Bits
  | [] => ((0,false),[])
  | b::s => let z := readNum s; ((z.1,b),z.2)

private theorem read_lit (l : Lit) (s : Bits) : readLit (lit l s) = (l,s) := by
  simp [readLit,lit]

def sat : SATEncoding := fun f => table (table lit) f []
def readSAT (s : Bits) : CNF := (readTable (readTable readLit) s).1

theorem sat_roundtrip (f : CNF) : readSAT (sat f) = f := by
  simp [readSAT,sat,read_table (read_table read_lit)]

theorem literal_bound {f : CNF} {c : List Lit} (mem : c ∈ f) {l : Lit}
    (hit : l ∈ c) : l.1 < arity f := by
  let step := fun (n : Nat) (x : Lit) => max n (x.1+1)
  suffices ∀ xs n, n ≤ List.foldl step n xs ∧ ∀ x ∈ xs, x.1 < xs.foldl step n from
    (this f.flatten 0).2 l (List.mem_flatten.mpr ⟨_,mem,hit⟩)
  intro xs
  induction xs with
  | nil => simp
  | cons y ys ih =>
    intro n
    obtain ⟨le,ok⟩ := ih (step n y)
    rw [List.foldl_cons]
    exact ⟨Nat.le_trans (Nat.le_max_left _ _) le,fun x m =>
      (List.mem_cons.mp m).elim
        (fun eq => eq.symm ▸ Nat.le_trans (Nat.le_max_right _ _) le) (ok x)⟩

theorem sat_size {f : CNF} {k : Nat} (h : Width f k) :
    (sat f).length ≤ ((arity f+3)*k+2)*f.length+1 := by
  apply table_size ((arity f+3)*k+1)
  intro c mem rest
  apply Nat.le_trans (table_size (arity f+2) rest ?_)
  · exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left _ (h c mem)) 1) _
  intro a m xs
  have := literal_bound mem m
  simp only [lit,List.length_cons,num_length]
  omega

def clear : Code := .loop 0 none (.pop 0)

theorem clear_run (s : Bits) : Run clear s [] (2*s.length+1) := by
  induction s with
  | nil => exact .stop rfl
  | cons b bs ih =>
    have e := Exec.pop (i := 0) (m := SingleTime.start (b::bs))
    rw [show put (SingleTime.start (b::bs)) 0 ((SingleTime.start (b::bs)) 0).tail = SingleTime.start bs by
      funext i; cases i <;> rfl] at e
    rw [List.length_cons,Nat.mul_succ,show 2*bs.length+2+1 = 1+(2*bs.length+1)+1 by omega]
    exact Exec.more (by simp [SingleTime.start,put]) e ih

def frameOne : Code := paired clear

theorem frame_run (x : Bits) : Run frameOne x (pack [x]) (21*x.length+9) := by
  rw [show 21*x.length+9 = 2*x.length+1+19*x.length+8 by omega]
  exact paired_run (clear_run x)

theorem pack_length (x : Bits) : (pack [x]).length = 2*x.length + 1 := by
  change (frame x []).length = _
  induction x with
  | nil => rfl
  | cons b bs ih => rw [frame,List.length_cons,List.length_cons,ih,List.length_cons,Nat.mul_succ]

theorem package_run {x y : Bits} {t : Nat} {p : Code} (h : Run p x y t) :
    Run (.seq p frameOne) x (pack [y]) (t + (21*y.length + 9) + 1) :=
  .seq h (frame_run y)

#print axioms sat_roundtrip
#print axioms sat_size
#print axioms package_run
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.SelectBits
