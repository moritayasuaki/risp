import HandlerSCTSingleTarget

/-!
Finite undirected graphs. Vertices are exactly the endpoints that occur.
Each edge appears once in the input and twice in the adjacency list.
Simplicity and the degree condition are stable under unions whose
directed edge lists are disjoint.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.SingleCut

inductive Slot where
  | a | b | c
  deriving DecidableEq, Repr

inductive Vertex where
  | input (v : Nat)
  | occ (i : Nat) (j : Slot)
  | mid (i : Nat) (j : Slot) (side : Bool)
  | pad (i : Nat) (j : Slot)
  deriving DecidableEq, Repr

abbrev Edge := Vertex × Vertex
abbrev Graph := List Edge
abbrev Color := Vertex → Bool

def arcs (g : Graph) : Graph := g.flatMap fun e => [e,e.swap]

def score (f : Color) (g : Graph) := g.countP (fun e => f e.1 != f e.2)

def Reaches (g : Graph) (k : Nat) := ∃ f, k ≤ score f g

structure Proper (g : Graph) : Prop where
  simple : (arcs g).Nodup
  degree : ∀ u v, (u,v) ∈ arcs g → ∃ w, (u,w) ∈ arcs g ∧ v ≠ w

structure Ready (g : Graph) : Prop extends Proper g where
  large : 250 ≤ g.length
  odd : ∀ f, score f g < g.length

variable {g h : Graph}

@[simp] theorem arcs_append (g h : Graph) : arcs (g ++ h) = arcs g ++ arcs h := by
  simp [arcs]

@[simp] theorem score_append (f : Color) (g h : Graph) :
    score f (g ++ h) = score f g + score f h := by
  simp [score]

theorem empty : Proper [] := ⟨by simp [arcs],by simp [arcs]⟩

theorem Proper.join (a : Proper g) (b : Proper h)
    (disjoint : ∀ e ∈ arcs g, ∀ e' ∈ arcs h, e ≠ e') : Proper (g ++ h) := by
  constructor
  · rw [arcs_append]
    exact List.nodup_append.mpr ⟨a.simple,b.simple,disjoint⟩
  · intro u v m
    rw [arcs_append] at m ⊢
    rcases List.mem_append.mp m with left|right
    · obtain ⟨w,mem,ne⟩ := a.degree _ _ left
      exact ⟨w,List.mem_append_left _ mem,ne⟩
    · obtain ⟨w,mem,ne⟩ := b.degree _ _ right
      exact ⟨w,List.mem_append_right _ mem,ne⟩

def triangle (a b c : Vertex) : Graph := [(a,b),(b,c),(c,a)]
def square (a b c d : Vertex) : Graph := [(a,b),(b,c),(c,d),(d,a)]

theorem triangle_ok {a b c} (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    Proper (triangle a b c) := by
  constructor
  · simp [triangle,arcs,Prod.swap,ab,ac,bc,Ne.symm ab,Ne.symm ac,Ne.symm bc]
  intro u v edge
  simp [triangle,arcs,Prod.swap] at edge ⊢
  rcases edge with h|h|h|h|h|h
  · exact ⟨c,by grind⟩
  · exact ⟨c,by grind⟩
  · exact ⟨a,by grind⟩
  · exact ⟨a,by grind⟩
  · exact ⟨b,by grind⟩
  · exact ⟨b,by grind⟩

theorem square_ok {a b c d} (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) : Proper (square a b c d) := by
  constructor
  · simp [square,arcs,Prod.swap,ab,ac,ad,bc,bd,cd,Ne.symm ab,Ne.symm ac,Ne.symm ad,
      Ne.symm bc,Ne.symm cd]
  intro u v edge
  simp [square,arcs,Prod.swap] at edge ⊢
  rcases edge with h|h|h|h|h|h|h|h
  · exact ⟨d,by grind⟩
  · exact ⟨c,by grind⟩
  · exact ⟨a,by grind⟩
  · exact ⟨d,by grind⟩
  · exact ⟨b,by grind⟩
  · exact ⟨a,by grind⟩
  · exact ⟨c,by grind⟩
  · exact ⟨b,by grind⟩

theorem triangle_score (f : Color) (a b c : Vertex) :
    score f (triangle a b c) ≤ 2 ∧
    (score f (triangle a b c) = 2 ↔ ¬(f a = f b ∧ f b = f c)) := by
  cases ha : f a <;> cases hb : f b <;> cases hc : f c <;>
    simp [triangle,score,ha,hb,hc]

theorem square_score (f : Color) (a b c d : Vertex) :
    score f (square a b c d) ≤ 4 ∧
    (score f (square a b c d) = 4 ↔ f a = f c ∧ f b = f d ∧ f a ≠ f b) := by
  cases ha : f a <;> cases hb : f b <;> cases hc : f c <;> cases hd : f d <;>
    simp [square,score,ha,hb,hc,hd]

#print axioms triangle_ok
#print axioms square_ok
#print axioms triangle_score
#print axioms square_score
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.SingleCut
