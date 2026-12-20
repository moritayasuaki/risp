import HandlerSCTSeparated
import HandlerSCTDynamic
import HandlerSCTCount

/-!
Relate separated flags under the interleaved order to the known
six-node circuit for adjacent flags. Reordering a slot moves its test
level while preserving the logical source names carried by its arcs.
-/
namespace Risp.HandlerGroup.SizeChange.Separated
open ROBDD

/-- Adjacent flags can only copy the common source or keep their own
value. Slot zero is the strict self-arc witnessing progress. -/
private def Used (v : Var) :=
  if v.1 = 0 then v.2 = some (0,true)
  else v.2 = some (1,false) ∨ v.2 = some (v.1,false)

private def Supported (d : BDD) := ∀ f g : Var → Bool,
  (∀ v, Used v → f v = g v) → eval d f = eval d g

private theorem relevant (n x i : Nat) (a : Arc) (hit : (Correlated.graph n x).arcs[i]? = some a) :
    Used (i,a) := by
  match i with
  | 0 => cases hit; rfl
  | 1 => cases hit; exact .inl rfl
  | i+2 =>
    have hi := (List.getElem?_eq_some_iff.mp hit).choose
    simp [Correlated.graph] at hi
    rw [Correlated.slot_at n x i (by omega)] at hit
    cases hit
    cases x.testBit (i/2) <;> simp [Used,Correlated.slot]

private theorem supported (n : Nat) : Supported (Correlated.diagram n) := by
  intro f g eq
  apply Bool.eq_iff_iff.mpr
  rw [Correlated.eval_iff,Correlated.eval_iff]
  apply exists_congr
  intro a
  refine and_congr_right fun ha => ?_
  obtain ⟨x,_,rfl⟩ := (Correlated.exact_masks n a).mp ha
  rw [Accept.iff_lookup,Accept.iff_lookup]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro b
  exact forall_congr' fun h => by rw [eq _ (relevant n x i b h)]

private theorem support_node {v l r stamp} (rd : Reduced (.node v l r stamp))
    (supp : Supported (.node v l r stamp)) : Used v ∧ Supported l ∧ Supported r := by
  have branch (b : Bool) (f g : Var → Bool) (eq : ∀ w, Used w → f w = g w) :
      eval (.node v l r stamp) (assign f v b) = eval (.node v l r stamp) (assign g v b) :=
    supp _ _ fun w hw => by simp [assign,eq w hw]
  refine ⟨?_,fun f g eq => ?_,fun f g eq => ?_⟩
  · apply Classical.byContradiction
    intro miss
    refine rd.2.1 (canonical rd.2.2.2.2.1 rd.2.2.2.2.2 fun f => ?_)
    have h := supp (assign f v false) (assign f v true)
      (fun w hw => by simp [assign,show w ≠ v from fun e => miss (e ▸ hw)])
    simpa only [pick rd,Bool.false_eq_true,if_false,if_true] using h
  · simpa only [pick rd,Bool.false_eq_true,if_false] using branch false f g eq
  · simpa only [pick rd,if_true] using branch true f g eq

private def origin (n : Nat) (v : Var) : Var :=
  (v.1,v.2.map fun z => ((Layout.interleave n).decode z.1,z.2))

/-- On the variables actually used, renaming the physical self-origin
to its logical index preserves the arc order within every level. -/
private theorem before_origin (n : Nat) {v w : Var} (hv : Used v) (hw : Used w)
    (earlier : Before v w) : Before (origin n v) (origin n w) := by
  rcases earlier with lt | ⟨eq,lt⟩
  · exact .inl lt
  rcases v with ⟨i,a⟩
  rcases w with ⟨j,b⟩
  change i = j at eq
  subst j
  simp only [Used] at hv hw
  split at hv
  · rename_i zero
    rw [if_pos zero] at hw
    subst a b
    exact False.elim (Nat.lt_irrefl _ lt)
  rename_i nz
  rw [if_neg nz] at hw
  rcases hv with h|h <;> rcases hw with g|g <;> subst a b <;>
    try exact False.elim (Nat.lt_irrefl _ lt)
  · change 2*1+1 < 2*i+1 at lt
    refine .inr ⟨rfl,?_⟩
    change 2*(Layout.interleave n).decode 1+1 < 2*(Layout.interleave n).decode i+1
    rw [Layout.decode_second]
    have inj := (Layout.interleave n).encode_decode i
    by_cases zero : (Layout.interleave n).decode i = 0
    · rw [zero,Layout.encode_first] at inj; omega
    by_cases one : (Layout.interleave n).decode i = 1
    · rw [one,Layout.encode_second] at inj; omega
    omega
  · change 2*i+1 < 2*1+1 at lt
    omega

private def relabel (n : Nat) : BDD → BDD
  | .leaf b => .leaf b
  | .node v l r _ => mk (origin n v) (relabel n l) (relabel n r)

private theorem reduced_relabel (n : Nat) {d : BDD} (rd : Reduced d) (supp : Supported d) :
    Reduced (relabel n d) ∧ ∀ v, Used v → After v d → After (origin n v) (relabel n d) := by
  induction d with
  | leaf => exact ⟨trivial,fun _ _ _ => trivial⟩
  | node v l r stamp il ir =>
    obtain ⟨hv,sl,sr⟩ := support_node rd supp
    obtain ⟨_,_,al,ar,rl,rr⟩ := rd
    obtain ⟨low,lo⟩ := il rl sl
    obtain ⟨high,hi⟩ := ir rr sr
    exact ⟨mk_reduced low high (lo _ hv al) (hi _ hv ar),fun _ hu uv =>
      after_mk (before_origin n hu hv uv) (lo _ hv al) (hi _ hv ar)⟩

private theorem eval_relabel (n : Nat) (d : BDD) (f : Var → Bool) :
    eval (relabel n d) f = eval d (fun v => f (origin n v)) := by
  induction d with
  | leaf => rfl
  | node v l r stamp il ir => rw [relabel,eval_mk,eval,il,ir]

private theorem encoded_bound {n i : Nat} (hi : i < 2*n+2) :
    (Layout.interleave n).encode i < 2*n+2 := by
  match i with
  | 0 | 1 => simp <;> omega
  | i+2 =>
    by_cases left : i < n
    · rw [Nat.add_comm i,Layout.encode_left left]
      omega
    · rw [show i+2 = 2+n+(i-n) by omega,Layout.encode_right (by omega)]
      omega

/-- The left flag at physical level 2+2i belongs to logical slot 2+i.
Its partner at the next level belongs to logical slot 2+n+i. -/
private theorem entry {n x i : Nat} {a : Arc} (hit : (Correlated.graph n x).arcs[i]? = some a) :
    (graph n x).arcs[(Layout.interleave n).decode i]? = some (origin n (i,a)).2 := by
  match i with
  | 0 => cases hit; simp [graph,origin]
  | 1 => cases hit; simp [graph,origin]
  | i+2 =>
    have hi := (List.getElem?_eq_some_iff.mp hit).choose
    simp [Correlated.graph] at hi
    rw [Correlated.slot_at n x i (by omega)] at hit
    cases hit
    let j := i/2
    have hj : j < n := by unfold j; omega
    rcases show i+2 = 2+2*j ∨ i+2 = 3+2*j by unfold j; omega with left|right
    · rw [left,Layout.decode_left hj,Nat.add_comm 2 j,lookup n x j (by omega)]
      cases bit : x.testBit j <;>
        simp [origin,Correlated.slot,flag,hj,Layout.decode_left hj,bit,Nat.add_comm]
    · rw [right,Layout.decode_right hj,show 2+n+j = n+j+2 by omega,lookup n x (n+j) (by omega)]
      cases bit : x.testBit j <;>
        simp [origin,Correlated.slot,flag,show ¬ n+j < n by omega,Layout.decode_right hj,
          bit] <;> omega

private theorem accepted (n x : Nat) (v : Var → Bool) :
    Accept (fun i a => (Layout.interleave n).pull v (origin n (i,a))) 0
        (Correlated.graph n x).arcs ↔
    Accept (fun i a => v (i,a)) 0 (graph n x).arcs := by
  rw [Accept.iff_lookup,Accept.iff_lookup]
  constructor
  · intro physical i a hit
    let p := Layout.interleave n
    have hi := (List.getElem?_eq_some_iff.mp hit).choose
    have bound : p.encode i < (Correlated.graph n x).arcs.length := by
      simp only [graph,Correlated.graph,List.length_cons,List.length_map,List.length_range] at hi ⊢
      exact encoded_bound hi
    have get := List.getElem?_eq_getElem bound
    have eq := entry get
    rw [Layout.decode_encode,hit] at eq
    have sat := physical _ _ get
    simp only [Layout.pull,origin,p,Layout.decode_encode] at sat
    rw [Option.some.inj eq]
    exact sat
  · exact fun logical i a hit => logical _ _ (entry hit)

private def compact (n : Nat) := relabel n (Correlated.diagram n)

private theorem compact_eval (n : Nat) (v : Var → Bool) :
    eval (compact n) ((Layout.interleave n).pull v) = true ↔
      ∃ g ∈ saturate (base n), satisfies v g := by
  rw [compact,eval_relabel,Correlated.eval_iff]
  constructor
  · rintro ⟨g,hg,sat⟩
    obtain ⟨x,hx,rfl⟩ := (Correlated.exact_masks n g).mp hg
    exact ⟨graph n x,(exact_masks n _).mpr ⟨x,hx,rfl⟩,(accepted n x v).mp sat⟩
  · rintro ⟨g,hg,sat⟩
    obtain ⟨x,hx,rfl⟩ := (exact_masks n g).mp hg
    exact ⟨Correlated.graph n x,(Correlated.exact_masks n _).mpr ⟨x,hx,rfl⟩,
      (accepted n x v).mpr sat⟩

private theorem roots_eq {n : Nat} {s : Table}
    (h : Represents (Layout.interleave n) s (fun g => g ∈ saturate (base n))) (k : Key) :
    s.root k = compact n ∨ s.root k = .leaf false := by
  have bucket (g : Graph) (hg : g ∈ saturate (base n)) : key g = key (graph n 0) := by
    obtain ⟨x,_,rfl⟩ := (exact_masks n g).mp hg
    simp [key,graph]
  by_cases eq : k = key (graph n 0)
  · left
    have red : Reduced (compact n) := (reduced_relabel n (Correlated.reduced n) (supported n)).1
    apply canonical (h.reduced k) red
    intro f
    obtain ⟨v,rfl⟩ := (Layout.interleave n).surjective f
    apply Bool.eq_iff_iff.mpr
    rw [h.query,compact_eval]
    exact ⟨fun ⟨g,hg,_,hit⟩ => ⟨g,hg,hit⟩,
      fun ⟨g,hg,hit⟩ => ⟨g,hg,(bucket g hg).trans eq.symm,hit⟩⟩
  · right
    apply canonical (h.reduced k) (show Reduced (.leaf false) from trivial)
    intro f
    obtain ⟨v,rfl⟩ := (Layout.interleave n).surjective f
    apply Bool.eq_false_iff.mpr
    intro hit
    obtain ⟨g,hg,same,_⟩ := (h.query _ _).mp hit
    exact eq (same.symm.trans (bucket g hg))

private theorem image (n : Nat) (d z : BDD) (hz : Correlated.Nodes (relabel n d) z) :
    ∃ u, Correlated.Nodes d u ∧ z = relabel n u := by
  induction d with
  | leaf => contradiction
  | node v l r stamp il ir =>
    rw [relabel,mk] at hz
    split at hz
    · obtain ⟨u,hu,same⟩ := il hz
      exact ⟨u,.inr (.inl hu),same⟩
    · rename_i ne
      rcases hz with top | left | right
      · refine ⟨_,.inl rfl,?_⟩
        rw [relabel,mk,if_neg ne]
        exact top
      · obtain ⟨u,hu,same⟩ := il left
        exact ⟨u,.inr (.inl hu),same⟩
      · obtain ⟨u,hu,same⟩ := ir right
        exact ⟨u,.inr (.inr hu),same⟩

/-- Every live root sharing the interleaved layout fits in the
relabelled linear pool of the adjacent-pair circuit. -/
theorem interleaved {n : Nat} {s : Table}
    (h : Represents (Layout.interleave n) s (fun g => g ∈ saturate (base n))) :
    s.nodeCount ≤ 6*n+2 := by
  obtain ⟨pool,size,mem⟩ := Correlated.pool n
  rw [Table.nodeCount,Std.HashMap.fold_eq_foldl_toList,← Std.HashSet.length_toList,
    ← size,← List.length_map (f := relabel n) (as := pool)]
  apply size_le
  · exact Std.HashSet.distinct_toList.imp fun e eq => Bool.eq_false_iff.mp e (beq_iff_eq.mpr eq)
  intro z hz
  obtain ⟨⟨k,d⟩,inTable,node⟩ := (Correlated.walk ∅ s.data.toList z
    (Std.HashSet.mem_toList.mp hz)).resolve_left Std.HashSet.not_mem_empty
  have eq : s.root k = d := by
    rw [Table.root,Std.HashMap.getD_eq_getD_getElem?,
      Std.HashMap.mem_toList_iff_getElem?_eq_some.mp inTable]
    rfl
  change Correlated.Nodes d z at node
  rw [← eq] at node
  rcases roots_eq h k with main | bottom
  · rw [main] at node
    obtain ⟨u,hu,same⟩ := image n (Correlated.diagram n) z node
    exact List.mem_map.mpr ⟨u,mem u hu,same.symm⟩
  · rw [bottom] at node
    contradiction

/-- The same closure requires exponentially many decisions in natural
order and at most six per pair plus two after interleaving. -/
theorem savings {n : Nat} {s : Table} (ok : ROBDD.optimize (base n) = some s) :
    2^n ≤ s.nodeCount ∧
    (reorder Layout.natural (Layout.interleave n) s).nodeCount ≤ 6*n+2 :=
  ⟨lower_bound ok,interleaved ((reorder_represents _ (ROBDD.result ok).1 empty_good).congr
    (exact_paths ok))⟩

/-- Starting from the actual solver output in *any* order, one trial
of the interleaved order suffices. Keeping the old order on a tie or
rejecting a worse order also satisfies the bound. -/
theorem sift_bound {n : Nat} {s : Dynamic.State} (ok : Dynamic.optimize (base n) = some s) :
    (s.forest.tryOrder (Layout.interleave n)).cost ≤ 6*n+2 := by
  obtain ⟨t,ht,_⟩ := fixed n
  have paths (g : Graph) : s.forest.Member g ↔ g ∈ saturate (base n) :=
    (Dynamic.fixed_mem ok ht g).trans (exact_paths ht g)
  have valid := (Dynamic.result ok).1
  have small := interleaved (n := n)
    ((reorder_represents (Layout.interleave n) valid empty_good).congr paths)
  simp only [Forest.tryOrder]
  split
  · rename_i eq
    have rep := Represents.congr valid paths
    rw [eq] at rep
    exact interleaved rep
  split
  · exact small
  · rename_i no
    exact Nat.le_trans (Nat.le_of_not_gt no) small

#print axioms sift_bound
#print axioms interleaved
#print axioms savings
end Risp.HandlerGroup.SizeChange.Separated
