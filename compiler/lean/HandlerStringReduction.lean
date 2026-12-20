import HandlerCompressionSize
import HandlerStringSearch

/-!
A path consists of equations and inequations. Replace an inequation by
two equations exhibiting a common prefix followed by incompatible heads.
One head may be absent, accounting for strict prefixes. Two fresh letters
suffice to encode arbitrary data outside the literal alphabet injectively.
-/
namespace Risp.HandlerGroup.Recompress

open Strings (Word World Part Test)

namespace Reduction

private def point (n : Nat) := Char.ofOrdinal (Fin.ofNat Char.numCodePoints n)

private def firstFree (cs : List Char) : Nat → Option Char
  | 0 => none
  | n+1 => if point n ∈ cs then firstFree cs n else some (point n)

private def fresh (cs : List Char) := firstFree cs Char.numCodePoints

private theorem fresh_none {cs : List Char} (e : fresh cs = none) (c : Char) : c ∈ cs := by
  have known : ∀ n, firstFree cs n = none → ∀ i < n, point i ∈ cs := by
    intro n
    induction n with
    | zero => intro _ i hi; omega
    | succ n ih =>
      rw [firstFree]
      split
      · rename_i hit
        intro h i hi
        by_cases eq : i = n
        · exact eq.symm ▸ hit
        · exact ih h i (by omega)
      · intro h; contradiction
  have got := known _ e c.ordinal.val c.ordinal.isLt
  simpa [point, Fin.ofNat_val_eq_self] using got

private theorem fresh_not {cs : List Char} {c : Char} (e : fresh cs = some c) : c ∉ cs := by
  unfold fresh at e
  generalize Char.numCodePoints = n at e
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [firstFree] at e
    split at e
    · exact ih e
    · cases e; assumption

private def alphabet (cs : List Char) : List Char :=
  match fresh cs with
  | none => cs
  | some a =>
    match fresh (a :: cs) with
    | none => a :: cs
    | some b => b :: a :: cs

private def code (cs : List Char) (a b c : Char) : List Char :=
  if c ∈ cs then [c] else List.replicate c.toNat a ++ [b]

private theorem delimiter {a b : Char} (ne : a ≠ b)
    (i j : Nat) {xs ys : List Char}
    (h : List.replicate i a ++ b :: xs = List.replicate j a ++ b :: ys) :
    i = j ∧ xs = ys := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simpa using h
    | succ j => simp [List.replicate_succ, Ne.symm ne] at h
  | succ i ih =>
    cases j with
    | zero => simp [List.replicate_succ, ne] at h
    | succ j =>
      simp only [List.replicate_succ, List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl,rfl⟩ := ih j h.2
      exact ⟨rfl,rfl⟩

private theorem code_inj {cs : List Char} {a b : Char}
    (ha : a ∉ cs) (hb : b ∉ a :: cs) {xs ys : List Char}
    (h : xs.flatMap (code cs a b) = ys.flatMap (code cs a b)) : xs = ys := by
  simp only [List.mem_cons, not_or] at hb
  have first : ∀ c ∈ cs, ∀ i : Nat, ∀ x y : List Char,
      c :: x ≠ List.replicate i a ++ b :: y := by
    intro c hc i x y
    cases i <;> simp [List.replicate_succ] <;> rintro rfl
    · exact False.elim (hb.2 hc)
    · contradiction
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      rw [List.flatMap_cons] at h
      unfold code at h
      split at h <;> simp at h
  | cons x xs ih =>
    cases ys with
    | nil =>
      rw [List.flatMap_cons] at h
      unfold code at h
      split at h <;> simp at h
    | cons y ys =>
      rw [List.flatMap_cons, List.flatMap_cons] at h
      by_cases hx : x ∈ cs <;> by_cases hy : y ∈ cs <;>
        simp only [code, hx, hy, ↓reduceIte, List.append_assoc, List.singleton_append] at h
      · exact List.cons.injEq _ _ _ _ |>.mpr ⟨(List.cons.inj h).1, ih (List.cons.inj h).2⟩
      · exact False.elim (first x hx _ _ _ h)
      · exact False.elim (first y hy _ _ _ h.symm)
      · obtain ⟨same,rest⟩ := delimiter (Ne.symm hb.1) _ _ h
        exact List.cons.injEq _ _ _ _ |>.mpr ⟨Char.toNat_inj.mp same, ih rest⟩

private structure Coding (known alphabet : List Char) where
  encode : Char → List Char
  fixed : ∀ c ∈ known, encode c = [c]
  within : ∀ c, ∀ d ∈ encode c, d ∈ alphabet
  inj : ∀ {xs ys}, List.flatMap encode xs = List.flatMap encode ys → xs = ys

private def identityCode (known cs : List Char) (all : ∀ c, c ∈ cs) : Coding known cs where
  encode c := [c]
  fixed _ _ := rfl
  within _ c _ := all c
  inj := by intro xs ys h; simpa using h

private theorem coding (cs : List Char) : Nonempty (Coding cs (alphabet cs)) := by
  unfold alphabet
  split
  · rename_i h
    exact ⟨identityCode _ _ (fresh_none h)⟩
  · rename_i a ha
    split
    · rename_i h
      exact ⟨identityCode _ _ (fresh_none h)⟩
    · rename_i b hb
      refine ⟨⟨code cs a b, ?_, ?_, code_inj (fresh_not ha) (fresh_not hb)⟩⟩
      · intro c hc
        simp [code,hc]
      · intro c d hd
        unfold code at hd
        split at hd
        · simp at hd
          subst d
          simp_all
        · simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hd
          rcases hd with ⟨_,rfl⟩ | rfl <;> simp

private def embed : Part → Atom
  | .text c => .lit c.toNat
  | .var i => .var i

private def bound : Word → Nat
  | [] => 0
  | .text _ :: u => bound u
  | .var i :: u => max (i+1) (bound u)

private def letters : Word → List Char
  | [] => []
  | .text c :: u => c :: letters u
  | .var _ :: u => letters u

private def varLimit : List Test → Nat
  | [] => 0
  | (x,y,_) :: ts => max (max (bound x) (bound y)) (varLimit ts)

private def support : List Test → List Char
  | [] => []
  | (x,y,_) :: ts => (letters x ++ letters y) ++ support ts

private def Good (n : Nat) (cs : List Char) (ts : List Test) :=
  varLimit ts ≤ n ∧ ∀ c ∈ support ts, c ∈ cs

private theorem good_cons {n cs x y b ts} (h : Good n cs ((x,y,b)::ts)) :
    bound x ≤ n ∧ bound y ≤ n ∧ (∀ c ∈ letters x, c ∈ cs) ∧
    (∀ c ∈ letters y, c ∈ cs) ∧ Good n cs ts := by
  simp only [Good, varLimit, Nat.max_le, support, List.mem_append] at h ⊢
  exact ⟨h.1.1.1,h.1.1.2,fun c hc => h.2 c (.inl (.inl hc)),
    fun c hc => h.2 c (.inl (.inr hc)), h.1.2, fun c hc => h.2 c (.inr hc)⟩

private def Same (n : Nat) (f g : Valuation) := ∀ i < n, g i = f i

private theorem same_eval {n f g u} (agree : Same n f g) (hu : bound u ≤ n) :
    eval g (u.map embed) = eval f (u.map embed) := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    cases p with
    | text =>
      have eq := ih hu
      unfold eval at *
      simp [eq,embed,expand]
    | var i =>
      simp only [bound,Nat.max_le] at hu
      have eq := ih hu.2
      unfold eval at *
      simp only [List.map_cons,List.flatMap_cons,embed,expand,agree i hu.1,eq]

private def project (n : Nat) (f : Valuation) : World :=
  (List.range n).map fun i => String.ofList ((f i).map Char.ofNat)

private theorem project_eval {n u} (hu : bound u ≤ n) (f : Valuation) :
    Strings.eval (project n f) u = (eval f (u.map embed)).map Char.ofNat := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    cases p with
    | text c =>
      have eq := ih hu
      unfold eval Strings.eval at *
      simp [Strings.chars, embed, expand, eq]
    | var i =>
      simp only [bound,Nat.max_le] at hu
      have eq := ih hu.2
      unfold eval Strings.eval at *
      simp [Strings.chars, embed, expand, project, List.getElem?_range hu.1]
      exact eq

private def assign (w : World) (code : Char → List Char) : Valuation :=
  fun i => ((Strings.chars w (.var i)).flatMap code).map Char.toNat

private theorem assign_eval {cs as : List Char} (w : World) (k : Coding cs as)
    {u} (hu : ∀ c ∈ letters u, c ∈ cs) :
    eval (assign w k.encode) (u.map embed) = ((Strings.eval w u).flatMap k.encode).map Char.toNat := by
  induction u with
  | nil => rfl
  | cons p u ih =>
    cases p with
    | text c =>
      have lit := k.fixed c (hu c (by simp [letters]))
      have tail := ih (fun d hd => hu d (by simp [letters,hd]))
      unfold eval Strings.eval at *
      simp [Strings.chars, embed, expand, tail, lit]
    | var i =>
      have tail := ih hu
      unfold eval Strings.eval at *
      simp only [List.map_cons, List.flatMap_cons, embed, expand, tail,
        List.flatMap_append, List.map_append]
      rfl

private def suffix (a : Option Char) (xs : List Char) : List Char :=
  match a with
  | none => []
  | some c => c :: xs

private def heads (cs : List Char) := none :: cs.map some

private theorem split_ne {u v cs : List Char} (hu : ∀ c ∈ u, c ∈ cs)
    (hv : ∀ c ∈ v, c ∈ cs) (ne : u ≠ v) :
    ∃ p x y : List Char, ∃ a ∈ heads cs, ∃ b ∈ heads cs, a ≠ b ∧
      u = p ++ suffix a x ∧ v = p ++ suffix b y := by
  have present : ∀ c ∈ cs, some c ∈ heads cs := by
    intro c hc
    simp [heads,hc]
  have empty : none ∈ heads cs := by simp [heads]
  induction u generalizing v with
  | nil =>
    cases v with
    | nil => contradiction
    | cons d ys =>
      exact ⟨[],[],ys,none,empty,some d,present d (hv d (by simp)),by simp,rfl,rfl⟩
  | cons c xs ih =>
    have hc := present c (hu c (by simp))
    cases v with
    | nil => exact ⟨[],xs,[],some c,hc,none,empty,by simp,rfl,rfl⟩
    | cons d ys =>
      by_cases eq : c = d
      · subst d
        obtain ⟨p,x,y,a,ha,b,hb,diff,rfl,rfl⟩ :=
          ih (fun e he => hu e (by simp [he])) (v := ys)
            (fun e he => hv e (by simp [he])) (fun same => ne (by rw [same]))
        exact ⟨c::p,x,y,a,ha,b,hb,diff,rfl,rfl⟩
      · exact ⟨[],xs,ys,some c,hc,some d,present d (hv d (by simp)),by simp [eq],rfl,rfl⟩

/-- The two fresh words start with the same prefix variable. A missing
head denotes a strict prefix on that side. -/
private def side (n i : Nat) : Option Char → Seq
  | none => [.var n]
  | some c => [.var n, .lit c.toNat, .var i]

private def piece (n : Nat) (x y : Word) (a b : Option Char) : System :=
  [(x.map embed, side n (n+1) a), (y.map embed, side n (n+2) b)]

private def options (cs : List Char) (n : Nat) : Test → List System
  | (x,y,true) => [[(x.map embed,y.map embed)]]
  | (x,y,false) =>
    (heads cs).flatMap fun a =>
      ((heads cs).filter (· != a)).map fun b => piece n x y a b

private theorem mem_piece {cs n x y s} :
    s ∈ options cs n (x,y,false) ↔
      ∃ a ∈ heads cs, ∃ b ∈ heads cs, a ≠ b ∧ piece n x y a b = s := by
  simp [options, List.mem_flatMap,List.mem_map, and_assoc, ne_comm]

private def plans (cs : List Char) : Nat → List Test → List System
  | _, [] => [[]]
  | n, t::ts =>
    (options cs n t).flatMap fun q =>
      (plans cs (n+3) ts).map (q ++ ·)

private theorem projects_side {a b : Option Char} (ne : a ≠ b) (f : Valuation) (n : Nat) :
    (eval f (side n (n+1) a)).map Char.ofNat ≠
    (eval f (side n (n+2) b)).map Char.ofNat := by
  cases a <;> cases b <;> simp [side,eval,expand] at *
  exact fun same => False.elim (ne same)

private theorem plans_sound {m cs ts n q f}
    (good : Good m cs ts) (hit : q ∈ plans (alphabet cs) n ts) (model : Models f q) :
    Strings.Satisfies (project m f) ts := by
  induction ts generalizing n q with
  | nil => intro t ht; contradiction
  | cons t ts ih =>
    obtain ⟨x,y,b⟩ := t
    obtain ⟨hx,hy,_,_,tail⟩ := good_cons good
    obtain ⟨p,hp,ps⟩ := List.mem_flatMap.mp hit
    obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ps
    intro u hu
    rcases List.mem_cons.mp hu with rfl | later
    · have head : Models f p := fun e he => model e (List.mem_append_left _ he)
      simp only [Strings.Consistent, project_eval hx, project_eval hy]
      cases b with
      | true =>
        simp only [options,List.mem_singleton] at hp
        subst p
        have eq : eval f (x.map embed) = eval f (y.map embed) := head _ (List.mem_singleton_self _)
        simp [eq]
      | false =>
        obtain ⟨a,_,b,_,ne,rfl⟩ := mem_piece.mp hp
        have left : eval f (x.map embed) = eval f (side n (n+1) a) :=
          head _ (List.mem_cons_self ..)
        have right : eval f (y.map embed) = eval f (side n (n+2) b) :=
          head _ (List.mem_cons_of_mem _ (List.mem_singleton_self _))
        simp [left,right,projects_side ne f n]
    · exact ih tail hs (fun e he => model e (List.mem_append_right _ he)) u later

private def extend (f : Valuation) (n : Nat) (p x y : List Char) : Valuation :=
  fun i =>
    if i = n then p.map Char.toNat else
    if i = n+1 then x.map Char.toNat else
    if i = n+2 then y.map Char.toNat else f i

private theorem extend_same (f : Valuation) (n : Nat) (p x y : List Char) :
    Same n f (extend f n p x y) := by
  intro i hi
  simp [extend,show i ≠ n by omega,show i ≠ n+1 by omega,show i ≠ n+2 by omega]

private theorem piece_model {f g n p x y u v a b}
    (uok : bound u ≤ n) (vok : bound v ≤ n)
    (left : eval f (u.map embed) = (p ++ suffix a x).map Char.toNat)
    (right : eval f (v.map embed) = (p ++ suffix b y).map Char.toNat)
    (agree : Same (n+3) (extend f n p x y) g) : Models g (piece n u v a b) := by
  have old : Same n f g := by
    intro i hi
    exact (agree i (by omega)).trans (extend_same f n p x y i hi)
  intro e he
  rcases List.mem_cons.mp he with rfl | later
  · dsimp only
    rw [same_eval old uok, left]
    cases a <;> simp [eval,expand,side,suffix,agree n (by omega),agree (n+1) (by omega),extend]
  · obtain rfl := List.mem_singleton.mp later
    dsimp only
    rw [same_eval old vok, right]
    cases b <;> simp [eval,expand,side,suffix,agree n (by omega),agree (n+2) (by omega),extend]

private theorem extend_choice {m n cs x y b w f}
    (k : Coding cs (alphabet cs)) (le : m ≤ n)
    (agree : Same m (assign w k.encode) f)
    (hx : bound x ≤ m) (hy : bound y ≤ m)
    (cx : ∀ c ∈ letters x, c ∈ cs) (cy : ∀ c ∈ letters y, c ∈ cs)
    (sat : Strings.Consistent w (x,y,b)) :
    ∃ q ∈ options (alphabet cs) n (x,y,b), ∃ g, Same n f g ∧
      ∀ h, Same (n+3) g h → Models h q := by
  have lhs := (same_eval agree hx).trans (assign_eval w k cx)
  have rhs := (same_eval agree hy).trans (assign_eval w k cy)
  have within : ∀ xs : List Char, ∀ c ∈ xs.flatMap k.encode, c ∈ alphabet cs := by
    intro xs c hc
    obtain ⟨d,_,hd⟩ := List.mem_flatMap.mp hc
    exact k.within d c hd
  unfold Strings.Consistent at sat
  cases b with
  | true =>
    refine ⟨_,List.mem_singleton_self _,f,fun _ _ => rfl,?_⟩
    intro h same e he
    obtain rfl := List.mem_singleton.mp he
    dsimp only
    rw [same_eval same (u := x) (by omega), same_eval same (u := y) (by omega),
      lhs, rhs,sat.mpr rfl]
  | false =>
    have diff : (Strings.eval w x).flatMap k.encode ≠ (Strings.eval w y).flatMap k.encode :=
      fun eq => Bool.false_ne_true (sat.mp (k.inj eq))
    obtain ⟨p,u,v,a,ha,b,hb,ne,lx,ry⟩ := split_ne (within _) (within _) diff
    rw [lx] at lhs
    rw [ry] at rhs
    refine ⟨_,mem_piece.mpr ⟨a,ha,b,hb,ne,rfl⟩,_,extend_same f n p u v,?_⟩
    intro h same
    exact piece_model (Nat.le_trans hx le) (Nat.le_trans hy le) lhs rhs same

private theorem plans_complete {m n cs ts w f}
    (k : Coding cs (alphabet cs)) (le : m ≤ n)
    (agree : Same m (assign w k.encode) f)
    (good : Good m cs ts) (sat : Strings.Satisfies w ts) :
    ∃ q ∈ plans (alphabet cs) n ts, ∃ g, Same n f g ∧ Models g q := by
  induction ts generalizing n f with
  | nil => exact ⟨[],List.mem_singleton_self _,f,fun _ _ => rfl,by intro e he; contradiction⟩
  | cons t ts ih =>
    obtain ⟨x,y,b⟩ := t
    obtain ⟨hx,hy,cx,cy,rest⟩ := good_cons good
    obtain ⟨p,hp,g,old,preserves⟩ :=
      extend_choice k le agree hx hy cx cy (sat _ (List.mem_cons_self ..))
    obtain ⟨q,hq,h,same,tail⟩ := ih (n := n+3) (f := g) (by omega)
      (fun i hi => (old i (by omega)).trans (agree i hi))
      rest (fun t ht => sat t (List.mem_cons_of_mem _ ht))
    refine ⟨p ++ q,List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨q,hq,rfl⟩⟩,
      h,fun i hi => (same i (by omega)).trans (old i hi),?_⟩
    intro e he
    rcases List.mem_append.mp he with l | r
    · exact preserves h same e l
    · exact tail e r

end Reduction
open Reduction

/-- Finite disjunction of systems of positive equations. The checker
uses `decideTests` to explore these alternatives on demand. -/
def reduceTests (ts : List Test) : List System :=
  plans (alphabet (support ts).eraseDups) (varLimit ts) ts

theorem reduceTests_iff (ts : List Test) :
    (∃ s ∈ reduceTests ts, ∃ f, Models f s) ↔ ∃ w, Strings.Satisfies w ts := by
  have good : Good (varLimit ts) (support ts).eraseDups ts :=
    ⟨Nat.le_refl _, fun _ hc => List.mem_eraseDups.mpr hc⟩
  constructor
  · rintro ⟨s,hit,f,hf⟩
    exact ⟨_,plans_sound good hit hf⟩
  · rintro ⟨w,sat⟩
    obtain ⟨k⟩ := coding (support ts).eraseDups
    obtain ⟨q,hq,g,_,model⟩ := plans_complete k (Nat.le_refl _) (fun _ _ => rfl) good sat
    exact ⟨q,hq,g,model⟩

private def anyOption (cs : List Char) (n : Nat) (t : Test) (k : System → Bool) : Bool :=
  if t.2.2 then k [(t.1.map embed,t.2.1.map embed)]
  else (heads cs).any fun a => (heads cs).any fun b =>
    b != a && k (piece n t.1 t.2.1 a b)

private theorem anyOption_iff (cs : List Char) (n : Nat) (t : Test) (k : System → Bool) :
    anyOption cs n t k = true ↔ ∃ p ∈ options cs n t, k p = true := by
  obtain ⟨x,y,b⟩ := t
  cases b with
  | true => simp [anyOption,options]
  | false =>
    simp only [anyOption,Bool.false_eq_true,↓reduceIte,List.any_eq_true,
      Bool.and_eq_true,bne_iff_ne,mem_piece]
    constructor
    · rintro ⟨a,ha,b,hb,diff,hit⟩
      exact ⟨_,⟨a,ha,b,hb,Ne.symm diff,rfl⟩,hit⟩
    · rintro ⟨_,⟨a,ha,b,hb,diff,rfl⟩,hit⟩
      exact ⟨a,ha,b,hb,Ne.symm diff,hit⟩

private def searchTests (oracle : System → Bool) (cs : List Char) :
    Nat → List Test → System → Bool
  | _, [], acc => oracle acc
  | n, t::ts, acc =>
    anyOption cs n t fun p => searchTests oracle cs (n+3) ts (acc ++ p)

private theorem searchTests_iff (oracle : System → Bool) (cs : List Char) (n : Nat)
    (ts : List Test) (acc : System) :
    searchTests oracle cs n ts acc = true ↔ ∃ s ∈ plans cs n ts, oracle (acc ++ s) = true := by
  induction ts generalizing acc n with
  | nil => simp [searchTests,plans]
  | cons t ts ih =>
    rw [searchTests, anyOption_iff]
    simp only [ih,plans,List.mem_flatMap,List.mem_map,List.append_assoc]
    constructor
    · rintro ⟨p,hp,s,hs,hit⟩
      exact ⟨p ++ s,⟨p,hp,s,hs,rfl⟩,hit⟩
    · rintro ⟨_,⟨p,hp,s,hs,rfl⟩,hit⟩
      exact ⟨p,hp,s,hs,hit⟩

/-- Each strict-prefix or mismatch choice is tried only if all earlier
ones failed. The algorithm never constructs the Cartesian product. -/
def decideTests (oracle : System → Bool) (ts : List Test) : Bool :=
  searchTests oracle (alphabet (support ts).eraseDups) (varLimit ts) ts []

theorem decideTests_any (oracle : System → Bool) (ts : List Test) :
    decideTests oracle ts = true ↔ ∃ s ∈ reduceTests ts, oracle s = true := by
  simp only [decideTests, searchTests_iff, List.nil_append,reduceTests]

theorem decideTests_iff (oracle : System → Bool)
    (ok : ∀ s, oracle s = true ↔ ∃ f, Models f s) (ts : List Test) :
    decideTests oracle ts = true ↔ ∃ w, Strings.Satisfies w ts := by
  simp only [decideTests_any,ok,← reduceTests_iff]

/-- One inequation becomes two equations and adds at most two heads,
two common-prefix references and two suffix references. -/
def testBound : List Test → Nat
  | [] => 0
  | t::ts => t.1.length + t.2.1.length + 6 + testBound ts

private theorem plan_bounds {s : System} {ts : List Test} {cs n}
    (mem : s ∈ plans cs n ts) : s.length ≤ testBound ts ∧ mass s ≤ testBound ts := by
  induction ts generalizing n s with
  | nil =>
    simp only [plans,List.mem_singleton] at mem
    subst s
    exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons t ts ih =>
    obtain ⟨x,y,b⟩ := t
    obtain ⟨p,hp,ps⟩ := List.mem_flatMap.mp mem
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp ps
    have limits := ih hq
    have plus : mass (p ++ q) = mass p + mass q := by
      simp [mass,sides]
    rw [List.length_append, plus, testBound]
    dsimp only
    have bound : p.length ≤ 2 ∧ mass p ≤ x.length + y.length + 6 := by
      cases b with
      | true =>
        simp only [options,List.mem_singleton] at hp
        subst p
        simp [mass,sides]
      | false =>
        obtain ⟨a,_,b,_,_,rfl⟩ := mem_piece.mp hp
        cases a <;> cases b <;> simp [mass,sides,piece,side] <;> omega
    omega

private theorem variables_le_mass (s : System) : variables s ≤ mass s := by
  have single (u : Seq) : countVar u ≤ u.length := by
    induction u with
    | nil => exact Nat.le_refl _
    | cons p u ih =>
      cases p <;> simp only [countVar,List.length_cons] <;> omega
  unfold variables mass
  induction sides s with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (single x) ih

theorem reduceTests_fits {ts : List Test} {s : System} (mem : s ∈ reduceTests ts) :
    Fits (testBound ts) (testBound ts) s := by
  obtain ⟨len,size⟩ := plan_bounds (ts := ts) mem
  exact ⟨len,Nat.le_trans (variables_le_mass s) size,size⟩

#print axioms reduceTests_fits

#print axioms reduceTests_iff
#print axioms decideTests_iff
end Risp.HandlerGroup.Recompress
