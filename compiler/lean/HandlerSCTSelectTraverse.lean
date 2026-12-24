import HandlerSCTSelectTree
import HandlerSCTSelectLayer

/-! Traverse the explicit tree in postfix order. Both the operand stack
and the table of previously encountered subtrees have polynomial size. -/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Machine
open SingleTime

variable {I J : Type} {x y z : I → Bits}

open SelectBits

abbrev dead := BDD.leaf false

theorem read_size (s : List BDD) (t : Token) :
    (bits (readToken s t)).length ≤ (bits s).length + 4*(bits t).length + 40 := by
  rcases t with ⟨_|v,b⟩
  · simp [readToken]; omega
  have z : (bits (some v)).length = (bits v).length+1 := rfl
  match s with
  | [] | [_] | _::_::_ => simp [readToken,z]; omega

theorem Build.readOne {s : I → List BDD} {t : I → Token}
    (a : Build x s) (b : Build x t) : Build x (fun i => readToken (s i) (t i)) := by
  have v := b.fst.getD (Build.const _ (0,none))
  apply (b.fst.isSome.cond ((v.node (a.tl.hd dead) (a.hd dead)).cons a.tl.tl)
    (b.snd.leaf.cons a)).eq
  intro i
  rcases t i with ⟨_|_,_⟩ <;> rfl

theorem Build.scanTokens {u : I → List Token} (a : Build x u) :
    Build x (fun i => (u i).foldl readToken []) := by
  let z := Build.const x ([] : List BDD)
  apply a.foldl z (fun _ => readToken)
  · have arg := Build.read fun j : (I × List BDD) × Token => (j.1.2,j.2)
    exact (arg.fst.readOne arg.snd).extra
  apply accum a z _ (((Small.const x 4).mul a.size).add (.const x 40))
  intro i s t m
  have := bits_mem m
  have := read_size s t
  omega


theorem Build.splitTree {l : I → BDD} (a : Build x l) (h : ∀ i, Reduced (l i)) :
    Build x (fun i => children (l i)) := by
  have t := a.tokensOf.reverse
  have v := (t.hd (none,false)).fst
  have s := t.tl.reverse.scanTokens
  apply (v.isSome.cond (((v.getD (Build.const _ (0,none))).pair
    ((s.tl.hd dead).pair (s.hd dead))).some) (Build.const _ none)).eq
  intro i
  have rd := h i
  cases e : l i with
  | leaf => rfl
  | node v p q st =>
    rw [e] at rd
    obtain ⟨_,_,_,_,hl,hr⟩ := rd
    simp [tokens,children,List.foldl_append,read_tree hl,read_tree hr]


abbrev Tables := List BDD × List BDD

def record (seen : List BDD) (d : BDD) :=
  if seen.any (fun q => bits q == bits d) then seen else d::seen

def process (s : Tables) (t : Token) : Tables :=
  let a := readToken s.1 t
  (a,if t.1.isSome then record s.2 (a.headD dead) else s.2)

theorem Build.processOne {s : I → Tables} {t : I → Token}
    (a : Build x s) (b : Build x t) : Build x (fun i => process (s i) (t i)) := by
  have u := a.fst.readOne b
  have d := u.hd dead
  have test := a.snd.anyEach (p := fun i q => bits q == bits ((readToken (s i).1 (t i)).headD dead))
    ((mapperEl _ _).compare (d.outer _))
  exact u.pair (b.fst.isSome.cond (test.cond a.snd (d.cons a.snd)) a.snd)

theorem process_size (s : Tables) (t : Token) :
    (bits (process s t).2).length ≤ (bits s.2).length + (bits (process s t).1).length + 11 := by
  have hd (l : List BDD) : 2*(bits (l.headD dead)).length ≤ (bits l).length+10 := by
    cases l <;> simp [dead] <;> omega
  have := hd (readToken s.1 t)
  dsimp only [process,record]
  split <;> first | omega | split <;> (try simp only [bits_cons,frame_length]) <;> omega


def emptyTables : Tables := ([],[])

theorem process_bound (u : List Token) :
    let b := u.foldl process emptyTables
    (bits b.1).length ≤ 44 * (bits u).length ∧
    (bits b.2).length ≤ u.length * (44 * (bits u).length + 11) := by
  obtain ⟨w,rfl⟩ : ∃ w, u = List.reverse w := ⟨u.reverse, by simp⟩
  induction w with
  | nil => decide
  | cons t w ih =>
    rw [List.reverse_cons]
    let u := w.reverse
    let s := u.foldl process emptyTables
    have h : (bits (process s t).1).length ≤ 44*(bits (u++[t])).length := by
      have z : (bits s.1).length ≤ 44*(bits u).length := ih.1
      have := read_size s.1 t
      simp only [process,bits_append,List.length_append,bits_cons,frame_length,bits_nil,List.length_nil]
      omega
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil]
    refine ⟨h,?_⟩
    have m := Nat.mul_le_mul_left u.length (show 44*(bits u).length + 11 ≤
        44*(bits (u++[t])).length + 11 by rw [bits_append,List.length_append]; omega)
    have old : (bits s.2).length ≤ u.length * (44*(bits (u++[t])).length + 11) :=
      Nat.le_trans ih.2 m
    have := process_size s t
    change (bits (process s t).2).length ≤ (u++[t]).length*(44*(bits (u++[t])).length+11)
    rw [List.length_append,List.length_singleton,Nat.succ_mul]
    omega


theorem Build.tables {u : I → List Token} (a : Build x u) :
    Build x (fun i => (u i).foldl process emptyTables) := by
  apply a.foldl (Build.const _ emptyTables) (fun _ => process)
  · have arg := Build.read fun j : (I × Tables) × Token => (j.1.2,j.2)
    exact (arg.fst.processOne arg.snd).extra
  have n := (Small.const x 44).mul a.size
  obtain ⟨p,h⟩ := (((Small.const x 2).mul n).add (.const x 1)).add
    (a.size.mul (n.add (.const x 11)))
  refine ⟨p,fun i w v e => Nat.le_trans ?_ (h i)⟩
  have le : (bits w).length ≤ (bits (u i)).length := by
    rw [e,bits_append,List.length_append]; omega
  have z := process_bound w
  have m := Nat.mul_le_mul (Nat.le_trans (length_le w) le)
    (show 44*(bits w).length+11 ≤ 44*(bits (u i)).length+11 by omega)
  dsimp only
  generalize w.foldl process emptyTables = st at z ⊢
  cases st
  dsimp only at z
  rw [bits_pair,frame_length]
  omega


def Closed (xs : List BDD) : Prop :=
  ∀ d ∈ xs, Reduced d ∧ ∀ e, Reach d e → e ∈ xs

theorem skip {xs : List BDD} {d : BDD} (h : ∀ e, Reach d e → e ∈ xs) :
    (visit xs d).seen = xs := by
  cases d with
  | leaf => rfl
  | node v p q s =>
    rw [visit]
    dsimp only
    rw [seek_idx, if_pos (List.idxOf_lt_length_iff.mpr (h _ (.inl rfl)))]

theorem record_eq {xs : List BDD} {d : BDD} (h : Closed xs) (rd : Reduced d) :
    record xs d = if d ∈ xs then xs else d::xs := by
  have e : xs.any (fun q => bits q == bits d) = true ↔ d ∈ xs := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨q,m,c⟩
      exact tree_inj (h q m).1 rd (beq_iff_eq.mp c) ▸ m
    · exact fun m => ⟨d,m,by simp⟩
  simp only [record,e]

theorem descend_size {d e : BDD} (hit : Reach d e) :
    (bits e).length ≤ (bits d).length := by
  induction d with
  | leaf => contradiction
  | node v l r s il ir =>
    have := size_node v l r s
    rcases hit with eq|a|a
    · rw [eq]; exact Nat.le_refl _
    · have := il a; omega
    have := ir a; omega


theorem process_correct {d : BDD} (rd : Reduced d) (s xs : List BDD) (h : Closed xs) :
    (tokens d).foldl process (s,xs) = (d::s,(visit xs d).seen) ∧
    Closed (visit xs d).seen ∧
    ∀ e, e ∈ (visit xs d).seen ↔ e ∈ xs ∨ Reach d e := by
  induction d generalizing s xs with
  | leaf b => exact ⟨rfl,h,fun _ => by simp [visit,Reach]⟩
  | node v l r k il ir =>
    let d := BDD.node v l r k
    have st := rd.1
    obtain ⟨el,cl,ml⟩ := il rd.2.2.2.2.1 s xs h
    obtain ⟨er,cr,mr⟩ := ir rd.2.2.2.2.2 (l::s) _ cl
    let ys := (visit (visit xs l).seen r).seen
    have eq : (tokens d).foldl process (s,xs) = (d::s,record ys d) := by
      rw [show tokens d = _ from tokens.eq_2 ..,List.foldl_append,List.foldl_append,el,er]
      unfold d
      rw [st]
      rfl
    change _ = (d::s,_) ∧ _
    rw [eq,record_eq cr rd]
    by_cases m : d ∈ xs
    · have old := (h d m).2
      have a : (visit xs l).seen = xs := skip (fun e g => old e (.inr (.inl g)))
      have b : ys = xs := by
        unfold ys
        rw [a]
        exact skip (fun e g => old e (.inr (.inr g)))
      unfold ys at b
      rw [skip old,b,if_pos m]
      exact ⟨rfl,h,fun e => ⟨Or.inl,fun o => o.elim id (old e)⟩⟩

    have fresh : d ∉ ys := by
      intro hit
      rw [mr,ml] at hit
      have size : (bits l).length + (bits r).length < (bits d).length := size_node ..
      rcases hit with (u|u)|u
      · exact m u
      · have := descend_size u; omega
      have := descend_size u; omega
    have step : (visit xs d).seen = d::ys := by
      rw [visit]
      dsimp only
      rw [seek_idx,if_neg (fun e => m (List.idxOf_lt_length_iff.mp e))]
    rw [step,if_neg fresh]
    have mem (e) : e ∈ d::ys ↔ e ∈ xs ∨ Reach d e := by
      simp only [List.mem_cons,ys,mr,ml,d,Reach]
      grind
    refine ⟨rfl,?_,mem⟩
    intro a hit
    rcases List.mem_cons.mp hit with rfl | ma
    · exact ⟨rd,fun e w => (mem e).mpr (.inr w)⟩
    exact ⟨(cr a ma).1,fun e w => List.mem_cons_of_mem _ ((cr a ma).2 e w)⟩

theorem Build.postorder {d : I → BDD} (a : Build x d) (h : ∀ i, Reduced (d i)) :
    Build x (fun i => SelectBits.postorder (d i)) := by
  apply a.tokensOf.tables.snd.reverse.eq
  intro i
  rw [emptyTables,(process_correct (h i) [] [] (by simp [Closed])).1]
  rfl


theorem reach_red {root d : BDD} (good : Reduced root) (sub : Reach root d) :
    Reduced d := by
  have p := process_correct good [] [] (by simp [Closed])
  exact (p.2.1 d ((p.2.2 d).mpr (.inr sub))).1

theorem Build.countNodes {ds : I → List BDD} (a : Build x ds)
    (good : ∀ i d, d ∈ ds i → Reduced d) : Build x (fun i => count (ds i)) := by
  have u := a.flatMapEach (p := fun _ => SelectBits.postorder) ((mapperEl _ _).postorder
    (fun j => good j.val.1 _ j.property))
  have p := u.eraseReduced (by
    intro i d m
    obtain ⟨e,h,r⟩ := List.mem_flatMap.mp m
    exact reach_red (good i e h) (mem_postorder.mp r))
  apply p.length.eq
  intro i
  rw [← nodes_length]
  have same (d : BDD) : d ∈ ((ds i).flatMap SelectBits.postorder).eraseDups ↔ d ∈ nodes (ds i) := by
    simp [mem_nodes,mem_postorder]
  exact Nat.le_antisymm (size_le (erase_nd _) fun e => (same e).mp)
    (size_le (nodes_nodup _) fun e => (same e).mpr)

#print axioms Build.postorder
#print axioms Build.countNodes
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Machine
