import HandlerSCTSingleCut
import HandlerSCTSingleSAT

/-!
Each NAE triple gets a triangle of occurrence vertices and one square
per occurrence. Cutting all four edges of a square propagates the
literal's truth value, even for a repeated or negated occurrence.
The 84 independent triangles make every instance large and nonbipartite.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.SingleCut
open SingleSAT Vertex
abbrev Triple := Lit × Lit × Lit

def link (i : Nat) (j : Slot) (l : Lit) : Graph :=
  if l.2 then square (input l.1) (mid i j false) (occ i j) (mid i j true)
  else square (input l.1) (mid i j false) (mid i j true) (occ i j)

def ring (i : Nat) := triangle (occ i .a) (occ i .b) (occ i .c)
def extra (i : Nat) := triangle (pad i .a) (pad i .b) (pad i .c)

def piece (i : Nat) (t : Triple) :=
  ring i ++ link i .a t.1 ++ link i .b t.2.1 ++ link i .c t.2.2

def body : NAE → Graph
  | [] => []
  | t::ts => piece ts.length t ++ body ts

def padding : Nat → Graph
  | 0 => []
  | i+1 => extra i ++ padding i

def graph (ts : NAE) := body ts ++ padding 84
def threshold (ts : NAE) := 14 * ts.length + 168

private theorem link_length (i : Nat) (j : Slot) (l : Lit) : (link i j l).length = 4 := by
  unfold link
  split <;> rfl

private theorem padding_length (n : Nat) : (padding n).length = 3*n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [padding,List.length_append,ih,Nat.mul_succ,Nat.add_comm]; rfl

theorem graph_length (ts : NAE) : (graph ts).length = 15 * ts.length + 252 := by
  suffices (body ts).length = 15 * ts.length by
    rw [graph,List.length_append,this,padding_length]
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [body,piece,List.length_append,link_length,ih,List.length_cons,Nat.mul_succ,
      ring,triangle,List.length_nil]
    omega

private inductive Key where
  | cycle (i : Nat)
  | wire (i : Nat) (j : Slot)
  | spare (i : Nat)

/-- The key of an edge determines its unique component in the construction. -/
private def key : Edge → Key
  | (.pad i _,_) => .spare i
  | (.mid i j _ ,_) | (_,.mid i j _) | (.occ i j,.input _) | (.input _,.occ i j) => .wire i j
  | (.occ i _,_) => .cycle i
  | _ => .cycle 0

private theorem wire_key {i j l} {e : Edge} (mem : e ∈ arcs (link i j l)) :
    key e = .wire i j := by
  unfold link at mem
  split at mem <;> simp [arcs,square,Prod.swap] at mem <;>
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem cycle_key {i} {e : Edge} (mem : e ∈ arcs (ring i)) :
    key e = .cycle i := by
  simp [arcs,ring,triangle,Prod.swap] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem spare_key {i} {e : Edge} (mem : e ∈ arcs (extra i)) :
    key e = .spare i := by
  simp [arcs,extra,triangle,Prod.swap] at mem
  rcases mem with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem piece_key {i t} {e : Edge} (mem : e ∈ arcs (piece i t)) :
    key e = .cycle i ∨ ∃ j, key e = .wire i j := by
  simp only [piece,arcs_append,List.mem_append] at mem
  rcases mem with ((m|m)|m)|m
  · exact .inl (cycle_key m)
  all_goals exact .inr ⟨_,wire_key m⟩

private theorem link_ok (i : Nat) (j : Slot) (l : Lit) : Proper (link i j l) := by
  unfold link
  split <;> apply square_ok <;> simp

private theorem piece_ok (i : Nat) (t : Triple) : Proper (piece i t) := by
  have start : Proper (ring i) := by apply triangle_ok <;> simp
  refine ((start.join (link_ok ..) ?_).join (link_ok ..) ?_).join (link_ok ..) ?_
  · rintro e h _ g rfl
    have := (cycle_key h).symm.trans (wire_key g)
    contradiction
  · rintro e h _ g rfl
    rw [arcs_append] at h
    rcases List.mem_append.mp h with m|m
    · have := (cycle_key m).symm.trans (wire_key g)
      cases this
    · have := (wire_key m).symm.trans (wire_key g)
      cases this
  · rintro e h _ g rfl
    simp only [arcs_append,List.mem_append] at h
    rcases h with (m|m)|m
    · have := (cycle_key m).symm.trans (wire_key g)
      cases this
    all_goals
      have := (wire_key m).symm.trans (wire_key g)
      cases this

private theorem body_ok (ts : NAE) :
    Proper (body ts) ∧ ∀ e ∈ arcs (body ts), ∃ i < ts.length,
      key e = .cycle i ∨ ∃ j, key e = .wire i j := by
  induction ts with
  | nil => exact ⟨empty,by simp [body,arcs]⟩
  | cons t ts ih =>
    rw [body,List.length_cons]
    constructor
    · refine (piece_ok ..).join ih.1 ?_
      rintro e h _ g rfl
      obtain ⟨i,hi,c⟩ := ih.2 e g
      have := piece_key h
      grind
    intro e m
    rw [arcs_append] at m
    rcases List.mem_append.mp m with l|r
    · exact ⟨_,Nat.lt_succ_self _,piece_key l⟩
    obtain ⟨i,hi,c⟩ := ih.2 e r
    exact ⟨i,Nat.lt_succ_of_lt hi,c⟩

private theorem padding_ok (n : Nat) :
    Proper (padding n) ∧ ∀ e ∈ arcs (padding n), ∃ i < n, key e = .spare i := by
  induction n with
  | zero => exact ⟨empty,by simp [padding,arcs]⟩
  | succ n ih =>
    rw [padding]
    constructor
    · have start : Proper (extra n) := by apply triangle_ok <;> simp
      refine start.join ih.1 ?_
      rintro e h _ g rfl
      obtain ⟨i,hi,c⟩ := ih.2 e g
      have := spare_key h
      grind
    intro e m
    rw [arcs_append] at m
    rcases List.mem_append.mp m with l|r
    · exact ⟨_,Nat.lt_succ_self _,spare_key l⟩
    obtain ⟨i,hi,c⟩ := ih.2 e r
    exact ⟨i,Nat.lt_succ_of_lt hi,c⟩

theorem graph_ok (ts : NAE) : Proper (graph ts) := by
  refine (body_ok ts).1.join (padding_ok 84).1 ?_
  rintro e h _ g rfl
  obtain ⟨i,_,eq⟩ := (padding_ok _).2 e g
  obtain ⟨j,_,c⟩ := (body_ok _).2 e h
  grind

private def read (f : Color) := fun i => f (input i)

private def atSlot (t : Triple) : Slot → Lit
  | .a => t.1
  | .b => t.2.1
  | .c => t.2.2

private def paint (a : Nat → Bool) (row : Nat → Triple) : Color
  | .input v => a v
  | .occ i j => holds a (atSlot (row i) j)
  | .mid i j false => !a (atSlot (row i) j).1
  | .mid i j true => !holds a (atSlot (row i) j)
  | .pad _ .a => true
  | .pad _ _ => false

private theorem link_score (f : Color) (i : Nat) (j : Slot) (l : Lit) :
    score f (link i j l) ≤ 4 ∧
      (score f (link i j l) = 4 → f (occ i j) = holds (read f) l) := by
  unfold link
  split
  · rename_i e
    obtain ⟨le,ok⟩ := square_score f (input l.1) (mid i j false) (occ i j) (mid i j true)
    refine ⟨le,fun h => ?_⟩
    simpa [holds,read,e] using (ok.mp h).1.symm
  · rename_i e
    obtain ⟨le,ok⟩ := square_score f (input l.1) (mid i j false) (mid i j true) (occ i j)
    refine ⟨le,fun h => ?_⟩
    obtain ⟨_,eq,ne⟩ := ok.mp h
    simp [holds,read,e,← eq]
    cases ha : f (input l.1) <;> cases hb : f (mid i j false) <;> simp_all

private theorem link_paid (a : Nat → Bool) (row : Nat → Triple) (i : Nat) (j : Slot) :
    score (paint a row) (link i j (atSlot (row i) j)) = 4 := by
  unfold link
  split <;> rename_i e <;> apply (square_score ..).2.mpr <;>
    cases h : a (atSlot (row i) j).1 <;> simp [paint,holds,e,h]

private theorem piece_score (f : Color) (i : Nat) (t : Triple) :
    score f (piece i t) ≤ 14 ∧
      (score f (piece i t) = 14 → mixed (read f) t) := by
  obtain ⟨a,ha⟩ := link_score f i .a t.1
  obtain ⟨b,hb⟩ := link_score f i .b t.2.1
  obtain ⟨c,hc⟩ := link_score f i .c t.2.2
  obtain ⟨d,hd⟩ := triangle_score f (occ i .a) (occ i .b) (occ i .c)
  simp only [piece,score_append,ring]
  refine ⟨by omega,fun h => ?_⟩
  unfold mixed
  rw [← ha (by omega),← hb (by omega),← hc (by omega)]
  exact hd.mp (by omega)

private theorem piece_paid (a : Nat → Bool) (row : Nat → Triple) (i : Nat)
    (ok : mixed a (row i)) : score (paint a row) (piece i (row i)) = 14 := by
  have t : score (paint a row) (ring i) = 2 := (triangle_score ..).2.mpr ok
  have paid := link_paid a row i
  simp only [piece,score_append,t]
  rw [show (row i).1 = atSlot (row i) .a from rfl,
      show (row i).2.1 = atSlot (row i) .b from rfl,
      show (row i).2.2 = atSlot (row i) .c from rfl,paid,paid,paid]

private theorem body_score (f : Color) (ts : NAE) :
    score f (body ts) ≤ 14*ts.length ∧
      (score f (body ts) = 14*ts.length → ∀ t ∈ ts, mixed (read f) t) := by
  induction ts with
  | nil => simp [body,score]
  | cons t ts ih =>
    obtain ⟨le,ok⟩ := piece_score f ts.length t
    rw [body,score_append,List.length_cons,Nat.mul_succ]
    refine ⟨by omega,fun h z m => ?_⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ok (by omega)
    · exact ih.2 (by omega) z m

private theorem body_paid (a : Nat → Bool) (ts : NAE) (ok : ∀ t ∈ ts, mixed a t) :
    ∃ row : Nat → Triple, ∀ alt : Nat → Triple, (∀ i < ts.length, alt i = row i) →
      score (paint a alt) (body ts) = 14 * ts.length := by
  induction ts with
  | nil => exact ⟨fun _ => default,fun _ _ => rfl⟩
  | cons t ts ih =>
    obtain ⟨row,h⟩ := ih (fun z m => ok z (List.mem_cons_of_mem _ m))
    refine ⟨fun i => if i = ts.length then t else row i,?_⟩
    intro alt spec
    have top : alt ts.length = t := by simpa using spec ts.length (Nat.lt_succ_self _)
    have tl := h alt fun i hi => by simpa [Nat.ne_of_lt hi] using spec i (Nat.lt_succ_of_lt hi)
    have hd := piece_paid a alt ts.length (by rw [top]; exact ok _ List.mem_cons_self)
    rw [top] at hd
    rw [body,score_append,hd,tl,List.length_cons,Nat.mul_succ,Nat.add_comm]

private theorem pad_score (f : Color) (n : Nat) : score f (padding n) ≤ 2*n := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [padding,score_append,Nat.mul_succ,Nat.add_comm (2*n)]
    exact Nat.add_le_add (triangle_score ..).1 ih

private theorem pad_paid (a : Nat → Bool) (row : Nat → Triple) (n : Nat) :
    score (paint a row) (padding n) = 2*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hd : score (paint a row) (extra n) = 2 := (triangle_score ..).2.mpr (fun h => by
      have : true = false := h.1
      contradiction)
    rw [padding,score_append,hd,ih,Nat.mul_succ,Nat.add_comm]

theorem ready (ts : NAE) : Ready (graph ts) := by
  refine ⟨graph_ok ts,by rw [graph_length]; omega,?_⟩
  intro f
  rw [graph_length,graph,score_append]
  have := (body_score f ts).1
  have := pad_score f 84
  omega

theorem graph_iff (ts : NAE) : Reaches (graph ts) (threshold ts) ↔ NaeSat ts := by
  unfold Reaches graph threshold
  simp only [score_append]
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨le,good⟩ := body_score f ts
    have := pad_score f 84
    exact ⟨read f,good (by omega)⟩
  · rintro ⟨a,ok⟩
    obtain ⟨row,paid⟩ := body_paid a ts ok
    exact ⟨paint a row,by rw [paid row (by simp),pad_paid]; exact Nat.le_refl _⟩

theorem cnf_iff (f : CNF) : Reaches (graph (encode f)) (threshold (encode f)) ↔ Sat f :=
  (graph_iff _).trans (encode_iff _)

#print axioms graph_length
#print axioms graph_ok
#print axioms ready
#print axioms graph_iff
#print axioms cnf_iff
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.SingleCut
