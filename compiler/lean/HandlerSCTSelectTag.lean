import HandlerSCTSelectLoad
import HandlerSCTSelectFlag
import HandlerSCTSelectTagPieces
import HandlerSCTIndependent

/-!
The data forest of the selector reduction. Full words are assigned
to the compiled pairs and the unused words become guards.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.SelectTag
open SingleSAT SinglePivot SingleCosts
open Barrier (atom atom_dep chain chain_dep chain_reduced)

variable {f : CNF} {k : Nat} {g : Gadget} {ts xs ys : List Var} {t : Word}
  {d : BDD} {vs : List Test} {ds : List BDD}

def input (v : Test) : Var := (index v + 1,none)
def labs (o : Order) (us : List Test) := (sorted o us).map input
def payload (g : Gadget) := [chain true (labs naming g.support),atom (input g.last)]

private def decode (x : Var) : Test := match x.1 - 1 with
  | 0 => none
  | n+1 => some n

@[simp] private theorem left (x : Test) : decode (input x) = x := by cases x <;> rfl

private theorem perm (o : Order) (vs : List Test) : (sorted o vs).Perm vs :=
  List.mergeSort_perm ..

private theorem by_rank (o : Order) (vs : List Test) :
    (sorted o vs).Pairwise fun a b => o.rank a ≤ o.rank b := by
  have := List.pairwise_mergeSort (le := fun a b => decide (o.rank a ≤ o.rank b))
    (by simp; intro a b c; omega) (by simp; intro a b; omega) vs
  exact this.imp fun h => of_decide_eq_true h

theorem labs_length (o : Order) (vs : List Test) : (labs o vs).length = vs.length :=
  (List.length_map ..).trans (perm o vs).length_eq

theorem labs_data (o : Order) (vs : List Test) : Data (labs o vs) := by
  intro v m
  obtain ⟨w,_,rfl⟩ := List.mem_map.mp m
  exact Nat.zero_lt_succ _

theorem labs_before (nd : vs.Nodup) : (labs naming vs).Pairwise Before := by
  have distinct := nd.perm (perm naming vs).symm
  apply List.pairwise_map.mpr
  apply ((by_rank naming vs).and distinct).imp
  intro a b pair
  exact .inl (Nat.succ_lt_succ (Nat.lt_of_le_of_ne pair.1 (fun h => pair.2 (naming.unique a b h))))

theorem ordered_nd (s : xs.Pairwise Before) : xs.Nodup :=
  s.imp (fun lt eq => by subst_vars; exact lt.asymm lt)

private theorem ordered (nd : vs.Nodup) :
    ∃ o : Order, vs.Pairwise fun a b => o.rank a ≤ o.rank b := by
  induction vs with
  | nil => exact ⟨naming,.nil⟩
  | cons v us ih =>
    obtain ⟨no,n⟩ := List.nodup_cons.mp nd
    obtain ⟨o,r⟩ := ih n
    let p : Order := ⟨fun u => if u = v then 0 else o.rank u + 1,by
      intro a b h
      split at h <;> split at h
      · exact (by grind)
      · contradiction
      · contradiction
      · exact o.unique a b (Nat.succ.inj h)⟩
    refine ⟨p,List.pairwise_cons.mpr ⟨fun u _ => by simp [p],r.imp_of_mem ?_⟩⟩
    intro a b ha hb le
    have na : a ≠ v := by rintro rfl; contradiction
    have nb : b ≠ v := by rintro rfl; contradiction
    simpa [p,na,nb] using le

theorem recover (h : xs.Perm (labs naming vs)) (nd : vs.Nodup) :
    ∃ o, xs = labs o vs := by
  have p : (xs.map decode).Perm vs := by
    have m := (h.map decode).trans (((perm naming vs).map input).map decode)
    simpa [Function.comp_def] using m
  obtain ⟨o,r⟩ := ordered (nd.perm p.symm)
  have e := List.Perm.eq_of_pairwise (fun a b _ _ le ge => o.unique a b (Nat.le_antisymm le ge))
    r (by_rank o vs) (p.trans (perm o vs).symm)
  refine ⟨o,?_⟩
  rw [labs,← e,List.map_map]
  exact (List.map_id _).symm.trans (List.map_congr_left (l := xs) (f := input ∘ decode) (g := id) (by
    intro a ha
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp (h.subset ha)
    simp)).symm

private theorem perm_of_iff {α : Type} [DecidableEq α] {xs ys : List α}
    (a : xs.Nodup) (b : ys.Nodup) (m : ∀ x, x ∈ xs ↔ x ∈ ys) : xs.Perm ys := by
  apply List.perm_iff_count.mpr
  intro x
  simp only [a.count,b.count,m x]

theorem filtered (o : Order) {ws : List Test} (h : vs ⊆ ws) (nd : ws.Nodup) (n : vs.Nodup) :
    (labs o ws).filter (fun x => vs.contains (decode x)) = labs o vs := by
  have m : ((sorted o ws).filter vs.contains).Perm (sorted o vs) := by
    refine perm_of_iff ((nd.perm (perm o ws).symm).filter _) (n.perm (perm o vs).symm) ?_
    intro x
    rw [List.mem_filter,(perm o ws).mem_iff,(perm o vs).mem_iff,List.contains_iff_mem]
    exact ⟨And.right,fun hx => ⟨h hx,hx⟩⟩
  have e := List.Perm.eq_of_pairwise (fun a b _ _ le ge => o.unique a b (Nat.le_antisymm le ge))
    ((by_rank o ws).filter vs.contains) (by_rank o vs) m
  simpa only [labs,List.filter_map,Function.comp_def,left] using congrArg (List.map input) e

theorem input_mem (o : Order) {a : Test} (m : a ∈ vs) :
    input a ∈ labs o vs := List.mem_map_of_mem ((perm o vs).symm.subset m)

theorem payload_nd (ok : SinglePivot.Valid k g) : (payload g).Nodup := by
  have s := labs_before ok.2.1
  have ne : chain true (labs naming g.support) ≠ atom (input g.last) := by
    intro e
    have sub : labs naming g.support ⊆ [input g.last] := by
      intro v m
      have := (chain_dep true s _).mpr m
      rw [e] at this
      exact List.mem_singleton.mpr ((atom_dep _ _).mp this)
    have le := size_le (ordered_nd s) sub
    rw [labs_length,List.length_singleton] at le
    have := ok.2.2.1
    omega
  simp [payload,ne]

theorem payload_spec (ok : SinglePivot.Valid k g) (m : d ∈ payload g) :
    Reduced d ∧ ∀ v, Depends d v → v ∈ labs naming g.support := by
  have s := labs_before ok.2.1
  simp [payload] at m
  rcases m with rfl|rfl
  · exact ⟨chain_reduced _ s,fun v => (chain_dep true s v).mp⟩
  · exact ⟨chain_reduced _ (by simp),fun v dep =>
      (atom_dep _ v).mp dep ▸ input_mem _ ok.1⟩


private theorem empty_cost (xs : List Var) : problem.cost [] xs = 0 := by
  induction xs with
  | nil => rfl
  | cons v xs ih => simpa [Problem.cost,problem_step,advance] using ih

theorem payload_cost (o : Order) (ok : SinglePivot.Valid k g) (sub : g.support ⊆ vs)
    (nd : vs.Nodup) :
    (problem.cost (payload g) (labs o vs) : Int) = charge o g := by
  have spec := fun d m => payload_spec ok (d := d) m
  have split : Independent.Split (payload g) (payload g) [] (fun v => g.support.contains (decode v)) := by
    refine ⟨payload_nd ok,payload_nd ok,by simp,by simp,fun d m => (spec d m).1,by simp,?_,by simp⟩
    intro d m v dep
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ((spec d m).2 _ dep)
    rw [left,List.contains_iff_mem]
    exact (perm naming _).subset hx
  have p := (perm o g.support).trans (perm naming g.support).symm
  have q : (labs o g.support).Perm (labs naming g.support) := p.map input
  have r : (tests o g).Perm (tests naming g) := p.map label
  have b : 2 ≤ (labs naming g.support).length := by rw [labs_length]; exact ok.2.2.1
  have a : label g.last ∈ tests naming g :=
    List.mem_map_of_mem ((perm naming _).symm.subset ok.1)
  have l : (tests naming g).length = (labs naming g.support).length := by
    simp [tests,labs]
  have end_eq : (labs o g.support).getLast? = some (input g.last) ↔
      (tests o g).getLast? = some (label g.last) := by
    rw [tests,labs,List.getLast?_map,List.getLast?_map]
    cases (sorted o g.support).getLast? <;> simp [input,label]
  rw [split.cost,empty_cost,Nat.add_zero,filtered o sub nd ok.2.1,payload,SingleCosts.charge,SingleCosts.roots,
      SinglePair.pair_price (labs_before ok.2.1) q (input_mem naming ok.1) b,
      SinglePair.pair_price (stored ok) r a (by omega),q.length_eq,r.length_eq,l]
  simp only [end_eq]

open Matching in
private theorem atom_paid (h : Live ds ys)
    (sub : ∀ d ∈ ds, (label d).isSome → d ∈ xs.map atom) :
    paid ds ys ⊆ xs.map atom := by
  induction ys generalizing ds with
  | nil => simp [paid]
  | cons v ys ih =>
    intro e m
    rcases List.mem_append.mp m with here|later
    · obtain ⟨a,b⟩ := List.mem_filter.mp here
      exact sub _ a (dep_node (active_dep (h.red _ a) b))
    refine ih h.step ?_ later
    intro d hd node
    obtain ⟨a,ma,b,rfl⟩ := (mem_advance h.red).mp hd
    by_cases on : Depends a v
    · have use := sub a ma (dep_node on)
      obtain ⟨w,mw,rfl⟩ := List.mem_map.mp use
      have eq := (atom_dep w v).mp on
      subst v
      have red : Reduced (atom w) := chain_reduced _ (by simp)
      have e : cofactor w b (atom w) = .leaf b := by
        apply canonical (cofactor_reduced _ _ red) (show Reduced (.leaf b) from trivial)
        intro f
        rw [cofactor_eval _ _ red]
        simp only [atom,Barrier.chain_true] at red ⊢
        rw [ROBDD.pick red]
        cases b <;> rfl
      rw [e] at node
      contradiction
    rw [inactive (h.red _ ma) on] at node ⊢
    exact sub _ ma node

theorem atom_price (p : ys.Perm xs) (nd : xs.Nodup) : problem.cost (xs.map atom) ys = xs.length := by
  have h : Live (xs.map atom) xs := by
    refine ⟨List.pairwise_map.mpr (nd.imp fun ne eq => ne (atom_inj eq)),?_,nd,?_⟩
    · intro d m
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp m
      exact chain_reduced _ (by simp)
    intro v
    constructor
    · exact fun m => ⟨_,List.mem_map_of_mem m,(atom_dep v v).mpr rfl⟩
    rintro ⟨d,m,dep⟩
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp m
    rwa [(atom_dep ..).mp dep]
  rw [← Matching.paid_length,← List.length_map (f := atom) (as := xs)]
  apply len_eq (paid_nd (h.perm p)) h.nd
  intro d
  refine ⟨fun m => atom_paid (h.perm p) (fun _ m _ => m) m,?_⟩
  intro m
  obtain ⟨v,hv,rfl⟩ := List.mem_map.mp m
  exact (Matching.paid_root (h.perm p) (List.mem_map_of_mem hv) (dep_node ((atom_dep v v).mpr rfl))).1


def dataTests (f : CNF) := labs naming (testSet f)
def front (ts : List Var) (f : CNF) :=
  ((words ts).take (compile f).pairs.length).zip (compile f).pairs
def spares (ts : List Var) (f : CNF) := (words ts).drop (compile f).pairs.length
def pile (ts : List Var) (f : CNF) :=
  ((front ts f).map (fun a => (a.1,payload a.2))) ++ guards (spares ts f) (dataTests f)
def forest (B : Bank ts) (f : CNF) :=
  (B.pure ++ blocks (pile ts f)).eraseDups

def Plenty (ts : List Var) (f : CNF) := (compile f).pairs.length < (words ts).length

theorem data_pos (f : CNF) : Data (dataTests f) := labs_data _ _
theorem data_order (f : CNF) : (dataTests f).Pairwise Before := labs_before (universe_nodup _)
theorem data_nd (f : CNF) : (dataTests f).Nodup := ordered_nd (data_order f)

theorem assigned (ts : List Var) (f : CNF) : Reserve ts (spares ts f) := by
  have sub := List.drop_sublist (compile f).pairs.length (words ts)
  exact ⟨(words_nd ts).sublist sub,fun _ m => word_keys (sub.subset m)⟩

theorem ready (B : Bank ts) (h : Width f k) : Stage B (pile ts f) (forest B f) := by
  refine ⟨⟨?_,?_⟩,fun _ m => List.mem_eraseDups.mpr (List.mem_append_left _ m),
    fun _ m => List.mem_eraseDups.mpr (List.mem_append_right _ m),?_⟩
  · have e : (front ts f).map Prod.fst = (words ts).take (compile f).pairs.length :=
      List.map_fst_zip (by rw [List.length_take]; omega)
    simp only [pile,List.map_append,List.map_map,guards,Function.comp_def,e,spares]
    change ((words ts).take _ ++ ((words ts).drop (compile f).pairs.length).map id).Nodup
    rw [List.map_id,List.take_append_drop]
    exact words_nd ts
  · intro a m
    rcases List.mem_append.mp m with pair|guard
    · obtain ⟨⟨u,g⟩,mu,rfl⟩ := List.mem_map.mp pair
      obtain ⟨mt,mg⟩ := List.of_mem_zip mu
      have ok := (compile_bounds h).2 g mg
      refine ⟨word_keys (List.mem_of_mem_take mt),payload_nd ok,?_⟩
      intro d md
      obtain ⟨red,s⟩ := payload_spec ok md
      exact ⟨red,fun v dep => labs_data _ _ v (s v dep)⟩
    exact (guards_clean (assigned ts f) (data_nd f) (data_pos f)).good _ guard
  intro d md
  rcases List.mem_append.mp (List.mem_eraseDups.mp md) with a|a
  · exact .inl a
  · exact .inr (.inl a)

theorem child (h : Width f k) {a : Group} (ma : a ∈ pile ts f) (md : d ∈ a.2)
    {v} (dep : Depends d v) : v ∈ dataTests f := by
  rcases List.mem_append.mp ma with pair|guard
  · obtain ⟨⟨u,g⟩,mu,rfl⟩ := List.mem_map.mp pair
    have mg := (List.of_mem_zip mu).2
    have m := (payload_spec ((compile_bounds h).2 g mg) md).2 v dep
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
    exact input_mem naming (compile_support mg ((perm naming _).subset hx))
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp guard
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp md
  rwa [(atom_dep ..).mp dep]

theorem forest_order (B : Bank ts) (f : CNF) : (ts ++ dataTests f).Pairwise Before := by
  refine List.pairwise_append.mpr ⟨B.order,data_order f,?_⟩
  intro v mv w mw
  exact .inl (by rw [B.slots v mv]; exact data_pos _ _ mw)

theorem guard_sub (B : Bank ts) (f : CNF) :
    B.pure ++ blocks (guards (spares ts f) (dataTests f)) ⊆ forest B f := by
  intro d m
  apply List.mem_eraseDups.mpr
  rcases List.mem_append.mp m with a|a
  · exact List.mem_append_left _ a
  exact List.mem_append_right _ (by rw [pile,blocks,List.flatMap_append]; exact List.mem_append_right _ a)

theorem forest_live (B : Bank ts) (h : Width f k) (p : Plenty ts f) :
    Live (forest B f) (ts ++ dataTests f) := by
  have s := ready B h
  obtain ⟨t,m⟩ : ∃ t, t ∈ spares ts f :=
    List.exists_mem_of_ne_nil _ (by
      intro e
      have l := congrArg List.length e
      rw [spares,List.length_drop,List.length_nil] at l
      unfold Plenty at p
      omega)
  have a := assigned ts f
  refine ⟨unique_list _,s.red,ordered_nd (forest_order B f),?_⟩
  intro v
  constructor
  · intro mv
    rcases List.mem_append.mp mv with markvar|test
    · exact ⟨_,s.subset (B.all _ (a.full _ m)),
        (mark_dep (a.sorted B m) (leaf true) (by simp) v).mpr
          (.inl (by rw [a.full t m]; exact markvar))⟩
    exact ⟨_,guard_sub B f (List.mem_append_right _ (mem_guards.mpr ⟨t,m,v,test,rfl⟩)),
      atom_on (a.sorted B m) (data_pos f v test)⟩
  rintro ⟨d,md,dep⟩
  rcases s.cover d md with regular|ext|rfl
  · exact List.mem_append_left _ (B.small d regular v dep)
  · obtain ⟨g,mg,e,me,rfl⟩ := mem_blocks.mp ext
    have ok := s.clean.good g mg
    have nz : e ≠ .leaf false := by rintro rfl; rw [mark_zero] at dep; exact no_leaf _ _ dep
    rcases (mark_dep (ok.sorted B) (ok.ok _ me) nz v).mp dep with mt|on
    · rw [ok.full] at mt
      exact List.mem_append_left _ mt
    exact List.mem_append_right _ (child h mg me on)
  exact (no_leaf _ _ dep).elim


def fixed (B : Bank ts) (f : CNF) :=
  B.pure.length + (spares ts f).length * (dataTests f).length

theorem data_perm (o : Order) (f : CNF) :
    (labs o (testSet f)).Perm (dataTests f) :=
  ((perm o _).trans (perm naming _).symm).map input

private theorem price_sum (o : Order) (h : Width f k) (gs : List Gadget)
    (sub : gs ⊆ (compile f).pairs) :
    ((gs.map (fun g => problem.cost (payload g) (labs o (testSet f)))).sum : Int) =
    total o gs := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have m := sub (List.mem_cons_self (a := g))
    have e := payload_cost o ((compile_bounds h).2 _ m) (compile_support m) (universe_nodup f)
    have q := ih (fun _ a => sub (List.mem_cons_of_mem _ a))
    simp only [total,List.map_cons,List.sum_cons,Int.natCast_add,e] at q ⊢
    rw [q]

theorem cost (B : Bank ts) (h : Width f k) (p : Plenty ts f) (o : Order)
    (tag : Markers ys) (ord : (labs o (testSet f) ++ ys).Perm (ts ++ dataTests f)) :
    (problem.cost (forest B f) (labs o (testSet f) ++ ys) : Int) =
    fixed B f + total o (compile f).pairs := by
  have e : (front ts f).map Prod.snd = (compile f).pairs := by
    unfold Plenty at p
    exact List.map_snd_zip (by rw [List.length_take]; omega)
  have q := price_sum o h _ (show (front ts f).map Prod.snd ⊆ (compile f).pairs from
    by rw [e]; exact List.Subset.refl _)
  rw [show total o ((front ts f).map Prod.snd) = _ from congrArg (total o) e,List.map_map] at q
  have r (ws : List Word) :
      prices (guards ws (dataTests f)) (labs o (testSet f)) = ws.length * (dataTests f).length := by
    induction ws with
    | nil => simp [prices,guards]
    | cons x ws ih =>
      simp only [guards,prices,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,
        atom_price (data_perm o f) (data_nd f)] at ih ⊢
      omega
  rw [(ready B h).cost ((forest_live B h p).perm ord) (labs_data _ _) tag,pile,
    prices,List.map_append,List.sum_append,List.map_map]
  unfold prices at r
  rw [r,fixed]
  simp only [Function.comp_def] at q
  simp only [Function.comp_def,Int.natCast_add,q]
  omega

private theorem separated (ys : List Var) :
    ∃ us vs, ys = us ++ vs ∧ Data us ∧
      (Markers vs ∨ ∃ v tail w, vs = v :: tail ∧ v.1 = 0 ∧ w ∈ tail ∧ 0 < w.1) := by
  induction ys with
  | nil => exact ⟨[],[],rfl,by simp [Data],.inl (by simp [Markers])⟩
  | cons v ys ih =>
    by_cases z : v.1 = 0
    · refine ⟨[],v::ys,rfl,by simp [Data],?_⟩
      by_cases late : ∃ w ∈ ys, 0 < w.1
      · obtain ⟨w,m,pos⟩ := late
        exact .inr ⟨v,ys,w,rfl,z,m,pos⟩
      refine .inl ?_
      intro w m
      rcases List.mem_cons.mp m with rfl|m
      · exact z
      exact Nat.eq_zero_of_not_pos (fun pos => late ⟨w,m,pos⟩)
    obtain ⟨us,vs,rfl,d,t⟩ := ih
    refine ⟨v::us,vs,rfl,?_,t⟩
    intro w m
    rcases List.mem_cons.mp m with rfl|m
    · exact Nat.pos_of_ne_zero z
    · exact d _ m

private theorem data_part (B : Bank ts) (d : Data xs) (tag : Markers ys)
    (p : (xs ++ ys).Perm (ts ++ dataTests f)) : xs.Perm (dataTests f) := by
  have nd := (List.nodup_append.mp (p.symm.nodup (ordered_nd (forest_order B f)))).1
  refine perm_of_iff nd (data_nd f) ?_
  intro v
  constructor
  · intro m
    have n := p.subset (List.mem_append_left ys m)
    exact (List.mem_append.mp n).resolve_left (fun e => Nat.ne_of_gt (d v m) (B.slots v e))
  intro m
  have n := p.symm.subset (List.mem_append_right ts m)
  exact (List.mem_append.mp n).resolve_right (fun e => Nat.ne_of_gt (data_pos f _ m) (tag v e))



open SelectFlag (precedes pivot flag)

private theorem rank_bit (o : Order)
    (ordered : vs.Pairwise (fun x y => o.rank x ≤ o.rank y))
    (p : none ∈ vs) (w : some 0 ∈ vs) (ys : List Var) :
    precedes (vs.map input ++ ys) = !assignment o 0 := by
  induction vs with
  | nil => contradiction
  | cons x vs ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp ordered
    rw [List.map_cons,List.cons_append]
    by_cases hp : x = none
    · subst x
      have le := head (some 0) (by simpa using w)
      change precedes (pivot :: _) = _
      simp [precedes,List.idxOf_cons,show (pivot == flag) = false by decide,assignment,le]
    by_cases hw : x = some 0
    · subst x
      have le := head none (by simpa using p)
      have lt := Nat.lt_of_le_of_ne le (fun e => hp (o.unique _ _ e))
      change precedes (flag :: _) = _
      simp [precedes,List.idxOf_cons,assignment,lt]
    have np : input x ≠ pivot := fun e => hp (by
      change input x = input none at e
      simpa only [left] using congrArg decode e)
    have nw : input x ≠ flag := fun e => hw (by
      change input x = input (some 0) at e
      simpa only [left] using congrArg decode e)
    have eq := ih tail ((List.mem_cons.mp p).resolve_left (Ne.symm hp))
      ((List.mem_cons.mp w).resolve_left (Ne.symm hw))
    simp [precedes,List.idxOf_cons,show (input x == pivot) = false by simp [np],
      show (input x == flag) = false by simp [nw]] at eq ⊢
    exact eq

private theorem projection (B : Bank ts) (h : Width f k) (p : Plenty ts f)
    (ys : List Var) (perm : ys.Perm (ts ++ dataTests f)) :
    2 * fixed B f + (spares ts f).length ≤ 2 * problem.cost (forest B f) ys ∨
    ∃ o, (fixed B f : Int) + total o (compile f).pairs ≤ problem.cost (forest B f) ys ∧
      (0 < SingleTime.arity f → precedes ys = !assignment o 0) := by
  obtain ⟨us,vs,rfl,d,shape⟩ := separated ys
  rcases shape with tag|⟨v,tail,w,rfl,z,mw,pos⟩
  · obtain ⟨o,rfl⟩ := recover (data_part B d tag perm) (universe_nodup f)
    refine .inr ⟨o,Int.le_of_eq (cost B h p o tag perm).symm,?_⟩
    intro pos
    refine rank_bit o (by_rank o (testSet f)) ((SelectTag.perm o _).symm.subset List.mem_cons_self)
      ((SelectTag.perm o _).symm.subset ?_) _
    simp [testSet,pos]
  have mv := perm.subset (List.mem_append_right us (List.mem_cons_self (a := v)))
  have wtest := perm.subset (List.mem_append_right us (List.mem_cons_of_mem v mw))
  have test := (List.mem_append.mp wtest).resolve_left (fun x => Nat.ne_of_gt pos (B.slots _ x))
  have tag := (List.mem_append.mp mv).resolve_right (fun x => Nat.ne_of_gt (data_pos _ _ x) z)
  exact .inl (guard_lower (assigned ts f) B (data_nd f) (data_pos f) ((forest_live B h p).perm perm)
    d tag (guard_sub B f) test mw)

private def assemble (B : Bank ts) (h : Width f k) (p : Plenty ts f)
    (room : 2 * ((k + 2) * (compile f).pairs.length + 1) ≤ (spares ts f).length) :
    SingleCompose.Tagged (compile f).pairs k where
  ds := forest B f
  xs := ts ++ dataTests f
  live := forest_live B h p
  sorted := forest_order B f
  base := fixed B f
  spare := (spares ts f).length
  room := room
  place o := by
    have ord := ((data_perm o f).append_right ts).trans List.perm_append_comm
    exact ⟨_,ord,Int.le_of_eq (cost B h p o B.slots ord)⟩
  project ys perm := by
    rcases projection B h p ys perm with high|⟨o,low,_⟩
    · exact .inl high
    exact .inr ⟨o,low⟩

/-- Enough guard words to dominate both the price and the offset. -/
def demand (f : CNF) (k : Nat) :=
  (compile f).pairs.length + 2 * ((k + 2) * (compile f).pairs.length + 1) + (compile f).offset.natAbs
def tagTests (f : CNF) (k : Nat) := pins 0 ((demand f k).log2 + 1)

theorem capacity (f : CNF) (k : Nat) : demand f k < (words (tagTests f k)).length := by
  rw [words_length,tagTests,pins_length]
  exact Nat.lt_log2_self

def tagged (h : Width f k) : SingleCompose.Tagged (compile f).pairs k :=
  assemble (markers (demand f k).log2) h
    (show Plenty (tagTests f k) f from by
      have cap := capacity f k
      unfold Plenty demand at *
      omega)
    (by
      change _ ≤ (spares (tagTests f k) f).length
      have cap := capacity f k
      rw [spares,List.length_drop]
      unfold demand at cap
      omega)

theorem offset_le (h : Width f k) : (compile f).offset ≤ ((tagged h).base : Int) := by
  change _ ≤ (fixed (markers (demand f k).log2) f : Int)
  have cap := capacity f k
  have le : (compile f).offset.natAbs ≤ (spares (tagTests f k) f).length := by
    rw [spares,List.length_drop]
    unfold demand at cap
    omega
  have pos : 1 ≤ (dataTests f).length := by rw [dataTests,labs_length,universe_length]; omega
  have m := Nat.mul_le_mul_left (spares (tagTests f k) f).length pos
  unfold fixed
  unfold tagTests at le m
  omega

theorem tagged_length (h : Width f k) :
    (tagged h).xs.length = SingleTime.arity f + 1 + ((demand f k).log2 + 1) := by
  change (tagTests f k ++ dataTests f).length = _
  rw [List.length_append,dataTests,labs_length,universe_length,tagTests,pins_length,Nat.add_comm]

#print axioms tagged
#print axioms offset_le


theorem tagged_sat (h : Width f k) : ∃ r ∈ (tagged h).ds.map eval, ∃ a, r a = true := by
  have len := tagged_length h
  obtain ⟨v,m⟩ := List.exists_mem_of_ne_nil (tagged h).xs (by
    intro e
    rw [e,List.length_nil] at len
    omega)
  obtain ⟨d,md,a,ne⟩ := ((tagged h).live.support v).mp m
  refine ⟨eval d,List.mem_map_of_mem md,?_⟩
  cases e : eval d (assign a v false)
  · refine ⟨assign a v true,?_⟩
    cases q : eval d (assign a v true)
    · exact (ne (e.trans q.symm)).elim
    · rfl
  · exact ⟨_,e⟩

/-- Number of internal nodes visited by fully unfolding the tree, including
repeated visits to shared subdiagrams. -/
def weight : BDD → Nat
  | .leaf _ => 0
  | .node _ lo hi _ => 1 + weight lo + weight hi

theorem count_le_weight (d : BDD) : count [d] ≤ weight d := by
  induction d with
  | leaf b => exact Nat.le_refl _
  | node v l r stamp il ir =>
    let d := BDD.node v l r stamp
    have sub : nodes [d] ⊆ d :: (nodes [l] ++ nodes [r]) := by
      intro e m
      simpa [d,mem_nodes,Reach] using m
    have le := size_le (nodes_nodup _) sub
    rw [List.length_cons,List.length_append,nodes_length,nodes_length,nodes_length] at le
    change count [d] ≤ 1 + weight l + weight r
    omega

private theorem step_weight (v : Var) (b : Bool) (d : BDD) :
    weight (sign v b d) ≤ weight d + 1 := by
  by_cases eq : d = .leaf false
  · simp [eq,sign,mk,weight]
  cases b <;> simp [sign,mk,eq,Ne.symm eq,weight,Nat.add_comm]

theorem mark_weight (t : Word) (d : BDD) :
    weight (mark t d) ≤ t.length + weight d := by
  induction t with
  | nil => simp [mark]
  | cons z t ih =>
    obtain ⟨v,b⟩ := z
    rw [mark,List.length_cons]
    exact Nat.le_trans (step_weight ..) (by omega)

theorem chain_weight (xs : List Var) : weight (chain true xs) ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons v xs ih =>
    exact Nat.le_trans (step_weight v true (chain true xs)) (Nat.succ_le_succ ih)


theorem forest_weight (h : Width f k) {B : Bank ts} (eq : B.pure = only ts)
    (m : d ∈ forest B f) : weight d ≤ ts.length + (k + 1) := by
  have s := ready B h
  rcases s.cover d m with pure|block|rfl
  · rw [eq] at pure
    obtain ⟨_,u,sub,rfl⟩ := only_iff.mp pure
    have l := sub.length_le
    rw [keys,List.length_map] at l
    have zero : weight (.leaf true) = 0 := rfl
    exact Nat.le_trans (mark_weight ..) (by omega)
  · obtain ⟨g,mg,e,me,rfl⟩ := mem_blocks.mp block
    have len : g.1.length = ts.length := by
      simpa [keys] using congrArg List.length (s.clean.good g mg).full
    refine Nat.le_trans (mark_weight ..) (Nat.add_le_add (Nat.le_of_eq len) ?_)
    rcases List.mem_append.mp mg with pair|guard
    · obtain ⟨⟨u,g⟩,mu,rfl⟩ := List.mem_map.mp pair
      have cap := ((compile_bounds h).2 _ (List.of_mem_zip mu).2).2.2.2
      change e ∈ payload g at me
      simp [payload] at me
      rcases me with rfl|rfl
      · exact Nat.le_trans (chain_weight _) (by rw [labs_length]; exact cap)
      · exact Nat.le_trans (chain_weight [_]) (Nat.succ_le_succ (Nat.zero_le k))
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp guard
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp me
    exact Nat.le_trans (chain_weight [_]) (Nat.succ_le_succ (Nat.zero_le k))
  exact Nat.zero_le _

theorem tagged_weight (h : Width f k) :
    ∀ d ∈ (tagged h).ds, weight d ≤ (demand f k).log2 + 1 + (k+1) := by
  intro d m
  have e := forest_weight h (B := markers (demand f k).log2) rfl m
  rwa [pins_length] at e

theorem forest_size (h : Width f k) {B : Bank ts} (eq : B.pure = only ts)
    (m : d ∈ forest B f) : count [d] ≤ ts.length + (k + 1) :=
  Nat.le_trans (count_le_weight _) (forest_weight h eq m)

#print axioms tagged_weight

theorem tagged_count (h : Width f k) :
    count (tagged h).ds ≤ (tagged h).ds.length * ((demand f k).log2 + 1 + (k+1)) := by
  apply Space.forest_size
  intro d m
  have e := forest_size h (B := markers (demand f k).log2) rfl m
  rwa [pins_length] at e


theorem tagged_tracks (h : Width f k) (pos : 0 < SingleTime.arity f) :
    SelectFlag.TracksTags (tagged h) := by
  have p : Plenty (tagTests f k) f := by
    have cap := capacity f k
    unfold Plenty demand at *
    omega
  intro ys perm
  rcases projection (markers (demand f k).log2) h p ys perm with high|⟨o,low,bit⟩
  · exact .inl high
  exact .inr ⟨o,low,bit pos⟩

theorem tagged_names (h : Width f k) (pos : 0 < SingleTime.arity f) :
    pivot ∈ (tagged h).xs ∧ flag ∈ (tagged h).xs := by
  change pivot ∈ tagTests f k ++ dataTests f ∧ flag ∈ tagTests f k ++ dataTests f
  exact ⟨List.mem_append_right _ (input_mem naming (a := none) (by simp [testSet])),
    List.mem_append_right _ (input_mem naming (a := some 0) (by simp [testSet,pos]))⟩

private theorem pair_size (ps : List (Word × Gadget)) :
    (blocks (ps.map fun a => (a.1,payload a.2))).length = 2 * ps.length := by
  induction ps with
  | nil => simp [blocks]
  | cons p ps ih =>
    simp only [blocks,List.map_cons,List.flatMap_cons,List.length_append,List.length_map,
      List.length_cons,payload,List.length_nil] at ih ⊢
    omega

theorem forest_roots (B : Bank ts) (eq : B.pure = only ts) (f : CNF) :
    (forest B f).length ≤ 3^ts.length + 2 * (compile f).pairs.length +
      2^ts.length * (SingleTime.arity f + 1) := by
  have len : (front ts f).length ≤ (compile f).pairs.length := by
    rw [front,List.length_zip]
    omega
  have ss : (spares ts f).length ≤ 2^ts.length := by
    rw [spares,List.length_drop,words_length]; exact Nat.sub_le ..
  have sub (ds : List BDD) : ds.eraseDups.length ≤ ds.length :=
    size_le (unique_list _) (fun _ m => List.mem_eraseDups.mp m)
  refine Nat.le_trans (sub _) ?_
  rw [List.length_append,eq,pile,blocks,List.flatMap_append,List.length_append]
  change (only ts).length + ((blocks _).length + (blocks _).length) ≤ _
  rw [pair_size,guard_length,dataTests,labs_length,universe_length]
  have := only_bound ts
  have := Nat.mul_le_mul_right (SingleTime.arity f + 1) ss
  omega


/-- Polynomial in the arity and number of input clauses at fixed width. -/
def rootBudget (n m : Nat) := (2*m)^2 + 2*m + 2*m*(n+1)

theorem tagged_roots (h : Width f k) :
    (tagged h).ds.length ≤ rootBudget (SingleTime.arity f) (demand f k) := by
  have le := forest_roots (markers (demand f k).log2) rfl f
  rw [pins_length] at le
  have pos : demand f k ≠ 0 := by unfold demand; omega
  have twice : 2^((demand f k).log2 + 1) ≤ 2*demand f k := by
    rw [Nat.pow_succ,Nat.mul_comm 2]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le pos)
  have square : 3^((demand f k).log2 + 1) ≤ (2*demand f k)^2 := by
    refine Nat.le_trans ?_ (Nat.pow_le_pow_left twice 2)
    rw [← Nat.pow_mul,Nat.mul_comm _ 2,Nat.pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  exact Nat.le_trans le (Nat.add_le_add
    (Nat.add_le_add square (Nat.mul_le_mul_left 2 (show (compile f).pairs.length ≤ demand f k by
      unfold demand; omega))) (Nat.mul_le_mul_right _ twice))

theorem demand_bound (h : Width f k) :
    demand f k ≤ (2^k * k * f.length + 2 * ((k+2) * (2^k * k * f.length) + 1)) +
      (k+1)^2 * 2^k * f.length := by
  have le := (compile_bounds h).1
  exact Nat.add_le_add (Nat.add_le_add le (Nat.mul_le_mul_left _
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ le) _))) (compile_offset h)

#print axioms tagged_sat
#print axioms tagged_tracks
#print axioms tagged_count
#print axioms tagged_roots


/-! Uniform arity bounds for the boosted instance used when extracting
a SAT answer from a permutation. Clause deduplication is what makes the
bounds depend on the number of variables alone. -/

open SelectFlag (boost boost_width boost_length boost_arity_eq arity_dedup dedup_bound)
open SingleTime (arity)

def boosted (h : Width f k) := tagged (boost_width (SingleCompose.width h))

private def Bounded (k : Nat) (g : ∀ f : CNF, Width f k → Nat) : Prop :=
  ∃ d, ∀ (f : CNF) (h : Width f k), g f h ≤ (arity f + 2)^d

private theorem scalar (k a : Nat) : Bounded k (fun _ _ => a) :=
  ⟨a,fun _ _ => Nat.le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
    (Nat.pow_le_pow_left (by omega) _)⟩

private theorem linear (k : Nat) : Bounded k (fun f _ => arity f) :=
  ⟨1,fun _ _ => by rw [Nat.pow_one]; exact Nat.le_add_right ..⟩

variable {a b : ∀ f : CNF, Width f k → Nat}

private theorem Bounded.mono (ha : Bounded k a) (sub : ∀ f h, b f h ≤ a f h) : Bounded k b := by
  obtain ⟨i,p⟩ := ha
  exact ⟨i,fun f h => Nat.le_trans (sub f h) (p f h)⟩

private theorem Bounded.mul (ha : Bounded k a) (hb : Bounded k b) :
    Bounded k (fun f h => a f h * b f h) := by
  obtain ⟨i,p⟩ := ha
  obtain ⟨j,q⟩ := hb
  exact ⟨i+j,fun f h => by rw [Nat.pow_add]; exact Nat.mul_le_mul (p f h) (q f h)⟩

private theorem Bounded.add (ha : Bounded k a) (hb : Bounded k b) :
    Bounded k (fun f h => a f h + b f h) := by
  obtain ⟨i,p⟩ := ha
  obtain ⟨j,q⟩ := hb
  refine ⟨i+j+1,?_⟩
  intro f h
  have a' := Nat.le_trans (p f h)
    (Nat.pow_le_pow_right (by omega) (Nat.le_add_right i j))
  have b' := Nat.le_trans (q f h)
    (Nat.pow_le_pow_right (by omega) (Nat.le_add_left j i))
  change a f h + b f h ≤ _
  rw [Nat.pow_succ]
  exact Nat.le_trans (by omega : _ ≤ (arity f+2)^(i+j)*2)
    (Nat.mul_le_mul_left _ (by omega))

private theorem Bounded.pow (ha : Bounded k a) (m : Nat) :
    Bounded k (fun f h => (a f h)^m) := by
  obtain ⟨i,p⟩ := ha
  exact ⟨i*m,fun f h => by rw [Nat.pow_mul]; exact Nat.pow_le_pow_left (p f h) _⟩

private theorem demand_poly (k : Nat) :
    Bounded k (fun f _ => demand (boost f.eraseDups) (k+2)) := by
  have one := scalar k 1
  have two := scalar k 2
  have reduced : Bounded k (fun f _ => f.eraseDups.length) :=
    (((two.mul (linear k)).add one).pow k).mono (fun _ h => dedup_bound h)
  have len : Bounded k (fun f _ => (boost f.eraseDups).length) :=
    ((two.mul reduced).add one).mono (fun f _ => Nat.le_of_eq (boost_length f.eraseDups))
  have pairs := (scalar k (2^(k+2)*(k+2))).mul len
  have big := pairs.add (two.mul (((scalar k (k+2+2)).mul pairs).add one))
  have off := (scalar k ((k+2+1)^2*2^(k+2))).mul len
  exact (big.add off).mono (fun _ h => demand_bound (boost_width (SingleCompose.width h)))

/-- A single degree works for all deduplicated width-k instances. -/
theorem boosted_budget (k : Nat) :
    ∃ d, ∀ (f : CNF) (h : Width f k),
      count (boosted h).ds + (boosted h).ds.length + 1 ≤ (arity f + 2)^d := by
  have ar : Bounded k (fun f _ => arity (boost f.eraseDups)) :=
    ((linear k).add (scalar k 1)).mono (fun f _ => by rw [boost_arity_eq,arity_dedup]; exact Nat.le_refl _)
  have m := demand_poly k
  have two := (scalar k 2).mul m
  have one := scalar k 1
  have roots : Bounded k (fun _ h => (boosted h).ds.length) :=
    (((two.pow 2).add two).add (two.mul (ar.add one))).mono
      (fun _ h => tagged_roots (boost_width (SingleCompose.width h)))
  have lg : Bounded k (fun f _ => (demand (boost f.eraseDups) (k+2)).log2) :=
    m.mono (fun _ _ => Nat.log2_le_self _)
  have nodes : Bounded k (fun _ h => count (boosted h).ds) :=
    (roots.mul ((lg.add one).add (scalar k (k+2+1)))).mono
      (fun _ h => tagged_count (boost_width (SingleCompose.width h)))
  exact (nodes.add roots).add one


theorem log_positive (n : Nat) : 1 ≤ (n+2).log2 := by
  suffices ¬ (n+2).log2 < 1 by omega
  rw [Nat.log2_lt (by omega)]
  omega

theorem log_bound {m n d : Nat} (le : m ≤ (n+2)^d) :
    m.log2 ≤ (2*d)*(n+2).log2 := by
  have bound : m ≤ 2^((2*d)*(n+2).log2) := by
    rw [Nat.mul_right_comm,Nat.pow_mul]
    refine Nat.le_trans le (Nat.pow_le_pow_left ?_ _)
    have p := log_positive n
    exact Nat.le_trans (Nat.le_of_lt Nat.lt_log2_self)
      (Nat.pow_le_pow_right (by decide) (by omega))
  by_cases z : m = 0
  · subst m; exact Nat.zero_le _
  have e := (Nat.log2_lt z (k := (2*d)*(n+2).log2 + 1)).mpr
    (Nat.lt_of_le_of_lt bound (by
      rw [Nat.pow_succ]
      have := Nat.pow_pos (n := (2*d)*(n+2).log2) (by decide : 0 < 2)
      omega))
  omega

theorem boosted_tests (k : Nat) :
    ∃ c, ∀ (f : CNF) (h : Width f k),
      (boosted h).xs.length ≤ arity f + c*(arity f + 2).log2 := by
  obtain ⟨d,bound⟩ := demand_poly k
  refine ⟨2*d+3,?_⟩
  intro f h
  have e := log_bound (bound f h)
  change (demand (boost f.eraseDups) (k+2)).log2 ≤ _ at e
  have := log_positive (arity f)
  rw [boosted,tagged_length,boost_arity_eq,arity_dedup,Nat.add_mul]
  omega

theorem boosted_length_lower (h : Width f k) : arity f ≤ (boosted h).xs.length := by
  rw [boosted,tagged_length,boost_arity_eq,arity_dedup]
  omega

theorem boosted_names (h : Width f k) : pivot ∈ (boosted h).xs ∧ flag ∈ (boosted h).xs :=
  tagged_names _ (by rw [boost_arity_eq]; omega)

theorem boosted_tracks (h : Width f k) : SelectFlag.TracksTags (boosted h) :=
  tagged_tracks _ (by rw [boost_arity_eq]; omega)

#print axioms boosted_budget
#print axioms boosted_tests
#print axioms boosted_tracks


theorem tagged_xs (h : Width f k) : (tagged h).xs = tagTests f k ++ dataTests f := rfl

theorem data_range (f : CNF) :
    ∀ v ∈ dataTests f, 0 < v.1 ∧ v.1 ≤ arity f + 1 ∧ v.2 = none := by
  intro v m
  refine ⟨data_pos f _ m,?_⟩
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp m
  have e := (perm naming _).subset hx
  rcases List.mem_cons.mp e with rfl|e
  · simp [input,index]
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp e
  have := List.mem_range.mp hi
  simp [input,index]
  omega

def testCount (h : Width f k) :=
  let F := boost f.eraseDups
  let t := (demand F (k+2)).log2 + 1
  let H := 8192 * Selector.Bank.scale (boosted h).ds
  t + H + 1 + arity F + 1

theorem testCount_eq (h : Width f k) :
    testCount h = 8192 * Selector.Bank.scale (boosted h).ds + 1 + (boosted h).xs.length := by
  simp only [testCount]
  rw [boosted,tagged_length]
  omega

private theorem add_powers {n x y a b : Nat} (m : x ≤ (n+2)^a) (q : y ≤ (n+2)^b) :
    x+y ≤ (n+2)^(a+b+1) := by
  have e := Nat.le_trans m (Nat.pow_le_pow_right (by omega) (Nat.le_add_right a b))
  have g := Nat.le_trans q (Nat.pow_le_pow_right (by omega) (Nat.le_add_left b a))
  rw [Nat.pow_succ]
  exact Nat.le_trans (by omega : x+y ≤ (n+2)^(a+b)*2) (Nat.mul_le_mul_left _ (by omega))

/-- Joint budget for the selector decision tree and the data forest.
Both constants depend only on the input width. -/
theorem final_bounds (k : Nat) :
    ∃ c d, ∀ (f : CNF) (h : Width f k),
      testCount h ≤ arity f + c*(arity f+2).log2 ∧
      2^(1 + ((demand (boost f.eraseDups) (k+2)).log2 + 1) +
        8192 * Selector.Bank.scale (boosted h).ds) + count (boosted h).ds ≤ (testCount h + 2)^d := by
  obtain ⟨a,tests⟩ := boosted_tests k
  obtain ⟨b,nodes⟩ := boosted_budget k
  let c := a + 8192*(2*b+7) + 1
  refine ⟨c,c+b+1,?_⟩
  intro f h
  have log := log_bound (nodes f h)
  have pos := log_positive (arity f)
  have tl := tests f h
  have cap : testCount h ≤ arity f + c*(arity f+2).log2 := by
    rw [testCount_eq,Selector.Bank.scale,SelectCode.radius]
    unfold c
    rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 8192,Nat.add_mul]
    omega
  refine ⟨cap,?_⟩
  have le := boosted_length_lower h
  have n : arity f ≤ testCount h := by rw [testCount_eq]; omega
  have small : 1 + ((demand (boost f.eraseDups) (k+2)).log2 + 1) +
      8192 * Selector.Bank.scale (boosted h).ds ≤ c*(arity f+2).log2 := by
    simp only [testCount] at cap
    rw [boost_arity_eq,arity_dedup] at cap
    omega
  have exp := Nat.pow_le_pow_right (by decide : 0 < 2) small
  rw [Nat.mul_comm c,Nat.pow_mul] at exp
  have two : 2 ^ (arity f + 2).log2 ≤ arity f + 2 := Nat.log2_self_le (by omega)
  have power := Nat.le_trans exp (Nat.pow_le_pow_left two c)
  have countCap : count (boosted h).ds ≤ (arity f+2)^b :=
    Nat.le_trans (by omega) (nodes f h)
  exact Nat.le_trans (add_powers power countCap)
    (Nat.pow_le_pow_left (Nat.add_le_add_right n 2) _)

#print axioms final_bounds
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.SelectTag
