import HandlerSCTSelectAlgebra

/-! Iterating over framed sequences with an accumulator. The bound
on every reachable prefix prevents repeated squaring of a program
output from being mistaken for a polynomial loop. -/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Machine
open SingleTime

variable {I J : Type} {x y z : I → Bits}

variable {α β γ : Type} [Wire α] [Wire β] [Wire γ]
  {f g : I → List α} {init : I → β}

theorem length_le (u : List α) : u.length ≤ (bits u).length := by
  induction u with
  | nil => simp
  | cons _ _ ih => simp; omega

theorem bits_append (u v : List α) : bits (u ++ v) = bits u ++ bits v := by
  have a (r s t : Bits) : frame r (s ++ t) = frame r s ++ t := by
    induction r <;> simp_all [frame]
  induction u with
  | nil => rfl
  | cons _ _ ih => simp [ih,a]

theorem bits_mem {a : α} {l : List α} (ma : a ∈ l) : (bits a).length < (bits l).length := by
  induction l with
  | nil => contradiction
  | cons b l ih =>
    rcases List.mem_cons.mp ma with eq|m
    · subst b; simp; omega
    have := ih m
    simp; omega

theorem Build.isEmpty (l : Build x f) : Build x (fun i => (f i).isEmpty) :=
  l.raw.empty.eq fun i => by
    dsimp only
    cases f i with
    | nil => rfl
    | cons a t => simp; cases bits a <;> simp [frame]

theorem Build.hd (l : Build x f) (v : α) : Build x (fun i => (f i).headD v) := by
  apply Build.branch l.isEmpty
  · exact (Build.const _ v).eq fun i => by simp [List.isEmpty_iff.mp i.property]
  have a := l.raw.reindex (fun i : {i // (f i).isEmpty = false} => i.val)
  apply Can.left (z := fun i => bits (f i.val).tail)
  exact a.eq fun i => by
    have := i.property
    cases h : f i.val <;> simp [h] at this ⊢

theorem Build.tl (l : Build x f) : Build x (fun i => (f i).tail) := by
  apply Build.branch l.isEmpty
  · exact (Build.const _ []).eq fun i => by simp [List.isEmpty_iff.mp i.property]
  have a := l.raw.reindex (fun i : {i // (f i).isEmpty = false} => i.val)
  apply Can.right (y := fun i => ((f i.val).head?.map bits).getD [])
  exact a.eq fun i => by
    have := i.property
    cases h : f i.val <;> simp [h] at this ⊢

theorem Build.append (a : Build x f) (b : Build x g) : Build x (fun i => f i ++ g i) :=
  (a.raw.append b.raw).eq fun _ => (bits_append ..).symm

abbrev Acc (x : I → Bits) (f : I → List α) (init : I → β) (op : I → β → α → β) :=
  ∃ p : Poly, ∀ i u v, f i = u ++ v →
    (bits (u.foldl (op i) (init i))).length ≤ p.atN (x i).length

private def input (x : I → Bits) (j : (I × β) × List α) : Bits :=
  frame (x j.1.1) (bits (j.1.2,j.2))

private def output (x : I → Bits) (op : I → β → α → β) : (I × β) × List α → Bits
  | ((_,b),[]) => false::bits b
  | ((i,b),a::as) => true::input x ((i,op i b a),as)


abbrev Items (f : I → List α) (β : Type) := {p : (I × β) × α // p.2 ∈ f p.1.1}
abbrev States (f : I → List α) (β : Type) := {p : (I × β) × List α // p.2 ⊆ f p.1.1}

theorem Can.prepend {r : J → Bits} (a : Can x y) (b : Can y z) (d : J → I)
    (e : Can r (fun j => x (d j))) : Can r (fun j => z (d j)) :=
  e.thenDo ((a.thenDo b).reindex d)

private theorem advance (x : I → Bits) (op : I → β → α → β)
    (step : Build (fun j : Items f β => frame (x j.val.1.1) (bits (j.val.1.2,j.val.2)))
      (fun j => op j.val.1.1 j.val.1.2 j.val.2)) :
    Can (fun j : States f β => input x j.val) (fun j => output x op j.val) := by
  let ctx := fun j : States f β => input x j.val
  have env : Can ctx (fun j => x j.val.1.1) :=
    Can.left (z := fun j => bits (j.val.1.2,j.val.2)) (Can.id ctx)
  have pair : Build ctx (fun j => (j.val.1.2,j.val.2)) :=
    Can.right (y := fun j : States f β => x j.val.1.1) (Can.id ctx)
  apply Can.flag (b := fun j => j.val.2.isEmpty) pair.snd.isEmpty.raw
  · exact (pair.fst.raw.reindex Subtype.val).push false |>.eq fun j => by
      rcases j with ⟨⟨⟨⟨i,b⟩,l⟩,h⟩,e⟩
      cases l <;> first | rfl | contradiction
  let key : {j : States f β // j.val.2.isEmpty = false} → Items f β := fun j =>
    ⟨(j.val.val.1,j.val.val.2.head (by simpa using j.property)),
      j.val.property (List.head_mem _)⟩
  have hd : Can (fun j => ctx j.val) (fun j => bits (key j).val.2) := by
    apply Can.left (z := fun j => bits j.val.val.2.tail)
    exact (pair.snd.raw.reindex Subtype.val).eq fun j => by
      rcases j with ⟨⟨⟨⟨i,b⟩,l⟩,h⟩,e⟩
      cases l <;> first | rfl | contradiction
  have next := ((env.reindex Subtype.val).pair ((pair.fst.raw.reindex Subtype.val).pair hd)).thenDo
    (step.raw.reindex key)
  exact ((env.reindex Subtype.val).pair (next.pair (pair.snd.tl.raw.reindex Subtype.val))).push true
    |>.eq fun j => by
      rcases j with ⟨⟨⟨⟨i,b⟩,l⟩,h⟩,e⟩
      cases l <;> first | rfl | contradiction


theorem Build.foldItems (l : Build x f) (a : Build x init) (op : I → β → α → β)
    (step : Build (fun j : Items f β => frame (x j.val.1.1) (bits (j.val.1.2,j.val.2)))
      (fun j => op j.val.1.1 j.val.1.2 j.val.2))
    (limit : Acc x f init op) : Build x (fun i => (f i).foldl (op i) (init i)) := by
  obtain ⟨p,prefixBound⟩ := limit
  let src (i : I) := input x ((i,init i),f i)
  have start : Can x src := (Can.id x).pair (a.pair l).raw
  have plen (i) : (src i).length = 2*(x i).length+1+
      (2*(bits (init i)).length+1+(bits (f i)).length) := by simp [src,input]
  let cap (i : I) := (src i).length + 2*p.atN (src i).length
  have count : Small src (fun i => (f i).length + 1) := by
    refine ⟨.arg,fun i => ?_⟩
    have := length_le (f i)
    simp only [Poly.atN,plen]; omega
  have width : Small src cap := ⟨.add .arg (.mul (.num 2) p),fun _ => Nat.le_refl _⟩
  apply start.thenDo
  apply Can.loop (advance x op step) count width
  intro i
  have walk (v u : List α) (e : f i = u ++ v) :
      Path (fun j : States f β => output x op j.val) (fun j => input x j.val)
        (input x ((i,u.foldl (op i) (init i)),v)) (bits ((f i).foldl (op i) (init i)))
        (v.length+1) (cap i) := by
    induction v generalizing u <;> (
      have le := Nat.le_trans (prefixBound i u _ e) (p.mono
        (show (x i).length ≤ (src i).length by rw [plen]; omega))
      have sub : ∀ v : List α, f i = u ++ v → v ⊆ f i :=
        fun _ eq _ m => eq.symm ▸ List.mem_append_right u m
      have bound (v : List α) (t : f i = u ++ v) :
          (input x ((i,u.foldl (op i) (init i)),v)).length ≤ cap i := by
        have h := plen i
        have d : (bits (f i)).length = (bits u).length + (bits v).length := by
          rw [t,bits_append,List.length_append]
        simp only [cap,input,frame_length,bits_pair] at *
        omega
      skip)
    · refine Path.done (source := fun j : States f β => input x j.val)
        ⟨((i,u.foldl (op i) (init i)),[]),sub _ e⟩ ?_ (bound _ e)
      simp [output,show f i = u by simpa using e]
    · rename_i v vs ih
      refine Path.more (mid := input x ((i,op i (u.foldl (op i) (init i)) v),vs)) (source := fun j : States f β => input x j.val)
        ⟨((i,u.foldl (op i) (init i)),v::vs),sub _ e⟩ ?_ (bound _ e) ?_
      · rfl
      simpa only [List.length_cons,List.foldl_append,List.foldl_cons,List.foldl_nil] using
        ih (u++[v]) (by simpa using e)
  exact walk (f i) [] rfl

theorem Build.foldl (l : Build x f) (a : Build x init) (op : I → β → α → β)
    (step : Build (fun j : (I × β) × α => frame (x j.1.1) (bits (j.1.2,j.2)))
      (fun j => op j.1.1 j.1.2 j.2))
    (limit : Acc x f init op) : Build x (fun i => (f i).foldl (op i) (init i)) :=
  l.foldItems a op (step.reindex Subtype.val) limit


theorem accum {c : I → Nat} (l : Build x f) (a : Build x init)
    (op : I → β → α → β) (cap : Small x c)
    (growth : ∀ i b t, t ∈ f i → (bits (op i b t)).length ≤ (bits b).length + c i) :
    Acc x f init op := by
  obtain ⟨p,h⟩ := a.size.add (l.size.mul cap)
  refine ⟨p,fun i u v e => ?_⟩
  have sub : u ⊆ f i := fun _ m => e.symm ▸ List.mem_append_left _ m
  have bound (u : List α) (b : β) (su : u ⊆ f i) :
      (bits (u.foldl (op i) b)).length ≤ (bits b).length + u.length*c i := by
    induction u generalizing b with
    | nil => simp
    | cons t ts ih =>
      obtain ⟨m,sub⟩ := List.cons_subset.mp su
      have := growth i b t m
      have := ih (op i b t) sub
      rw [List.foldl_cons,List.length_cons,Nat.succ_mul]; omega
  have le : u.length ≤ (bits (f i)).length := by
    have := length_le (f i)
    rw [e,List.length_append] at this
    rw [e]; omega
  exact Nat.le_trans (bound u _ sub) (Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ le) _) (h i))

theorem Build.extra {y : I → Bits} (a : Build x init) : Build (fun i => frame (y i) (x i)) init :=
  (Can.right (y := y) (z := x) (Can.id _)).thenDo a.raw
theorem Build.keep (a : Build x init) (y : I → Bits) : Build (fun i => frame (x i) (y i)) init :=
  (Can.left (y := x) (z := y) (Can.id _)).thenDo a.raw

theorem Build.reverse (l : Build x f) : Build x (fun i => (f i).reverse) := by
  let op := fun (_ : I) (r : List α) (v : α) => v::r
  have a : Build x (fun _ => ([] : List α)) := Build.const _ _
  have lim := accum l a op (((Small.const x 2).mul l.size).add (Small.const x 1)) (by
    intro i b v m
    have := bits_mem m
    simp [op]; omega)
  refine Build.eq (l.foldl a op ?_ lim) ?_
  · have h := Build.extra (y := fun j : (I × List α) × α => x j.1.1)
      (Build.read fun j => (j.1.2,j.2))
    exact h.snd.cons h.fst
  intro i
  suffices ∀ (t r : List α), t.foldl (op i) r = t.reverse ++ r from by simpa using this (f i) []
  intro t
  induction t with
  | nil => simp
  | cons v vs ih => intro r; rw [List.foldl_cons,ih]; simp [op]


theorem Build.length (l : Build x f) : Build x (fun i => (f i).length) := by
  let op := fun (_ : I) (n : Nat) (_ : α) => n+1
  have a := Build.const x (0 : Nat)
  have lim := accum l a op (Small.const x 1) (by simp [op])
  refine Build.eq (l.foldl a op ?_ lim) ?_
  · have h := Build.extra (y := fun j : (I × Nat) × α => x j.1.1)
      (Build.read fun j => (j.1.2,j.2))
    exact (h.fst.raw.push true).eq (by
      intro j; change _ = List.replicate (j.1.2 + 1) true
      rw [List.replicate_succ]; rfl)
  intro i
  suffices ∀ (t : List α) n, t.foldl (op i) n = n + t.length from by simpa using this (f i) 0
  intro t
  induction t with
  | nil => simp
  | cons v vs ih => intro n; rw [List.foldl_cons,ih,List.length_cons]; unfold op; omega

theorem Build.flat {f : I → List (List α)} (l : Build x f) :
    Build x (fun i => (f i).flatten) := by
  let op := fun (_ : I) (b a : List α) => b++a
  have a : Build x (fun _ => ([] : List α)) := Build.const _ _
  have lim := accum l a op l.size (by
    intro i b v m
    exact Nat.le_trans (Nat.le_of_eq (by rw [show op i b v = b ++ v from rfl,bits_append,List.length_append]))
      (Nat.add_le_add_left (Nat.le_of_lt (bits_mem m)) _))
  refine Build.eq (l.foldl a op ?_ lim) ?_
  · have h := Build.extra (y := fun j : (I × List α) × List α => x j.1.1)
      (Build.read fun j => (j.1.2,j.2))
    exact h.fst.append h.snd
  intro i
  suffices ∀ (t : List (List α)) r, t.foldl (op i) r = r ++ t.flatten from by simpa using this (f i) []
  intro t
  induction t with
  | nil => simp
  | cons v vs ih => intro r; rw [List.foldl_cons,ih]; simp [op]


abbrev Member (f : I → List α) := {p : I × α // p.2 ∈ f p.1}
abbrev Mapper (x : I → Bits) (f : I → List α) (g : I → α → β) :=
  Build (fun i : Member f => frame (x i.val.1) (bits i.val.2)) (fun i => g i.val.1 i.val.2)

theorem Build.mapEach (l : Build x f) {g : I → α → β} (b : Mapper x f g) :
    Build x (fun i => (f i).map (g i)) := by
  let op := fun (i : I) (r : List β) (t : α) => r ++ [g i t]
  have a : Build x (fun _ => ([] : List β)) := Build.const _ _
  obtain ⟨p,h⟩ := b.size
  obtain ⟨q,hq⟩ := (((Small.const x 2).mul (Small.id x)).add (Small.const x 1)).add l.size
  have cap : Small x (fun i => p.atN (q.atN (x i).length)) := ⟨.comp p q,fun _ => Nat.le_refl _⟩
  have lim := accum l a op (((Small.const x 2).mul cap).add (Small.const x 1)) (by
    intro i r t m
    have le : (bits (g i t)).length ≤ p.atN (q.atN (x i).length) :=
      Nat.le_trans (h ⟨(i,t),m⟩) (p.mono (by
        simp only [frame_length]
        exact Nat.le_trans (Nat.add_le_add_left (Nat.le_of_lt (bits_mem m)) _) (hq i)))
    simp [op,bits_append]; omega)
  refine Build.eq (l.foldItems a op ?_ lim) ?_
  · let key (j : Items f (List β)) : Member f := ⟨(j.val.1.1,j.val.2),j.property⟩
    let env (j : Items f (List β)) := x j.val.1.1
    let extra (j : Items f (List β)) := (j.val.1.2,j.val.2)
    have pair := Build.extra (y := env) (Build.read extra)
    have ctx := Can.left (y := env) (z := fun j => bits (extra j)) (Can.id _)
    have out : Build (fun j => frame (env j) (bits (extra j))) (fun j => g j.val.1.1 j.val.2) :=
      (ctx.pair pair.snd.raw).thenDo (b.raw.reindex key)
    exact pair.fst.append (out.cons (Build.const _ []))
  intro i
  suffices ∀ (t : List α) r, t.foldl (op i) r = r ++ t.map (g i) from by simpa using this (f i) []
  intro t
  induction t with
  | nil => simp
  | cons v vs ih => intro r; rw [List.foldl_cons,ih]; simp [op]

theorem Build.map (l : Build x f) {u : α → β} (b : Fast u) :
    Build x (fun i => (f i).map u) :=
  l.mapEach (g := fun _ => u) ((Build.read fun i : Member f => i.val.2).extra.mapFn b)

#print axioms Build.foldl
#print axioms Build.mapEach
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Machine
