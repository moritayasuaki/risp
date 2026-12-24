import HandlerSCTMatching
import HandlerSCTLevels

/-!
For distinct positive binary conjunctions, every root is one edge of
a simple graph. Testing an endpoint forces the other endpoint as a
singleton residual. These paid singletons form a vertex cover. Putting
a minimum cover last attains the lower bound, including on odd cycles
where disjoint edge packing alone may be insufficient.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Cover

open Matching

def edge : BDD → Option (Var × Var)
  | .node u (.leaf false) (.node v (.leaf false) (.leaf true) _) _ => some (u,v)
  | _ => none

def eligible (ds : List BDD) := (decisions ds).all fun d => (edge d).isSome

def covers (ds : List BDD) (vs : List Var) :=
  (decisions ds).all fun d => (edge d).any fun (x,y) => vs.contains x || vs.contains y

private def atom (v : Var) : BDD :=
  .node v (.leaf false) (.leaf true) (nodeHash v (.leaf false) (.leaf true))

private theorem atom_reduced (w : Var) : Reduced (atom w) :=
  ⟨rfl,by simp,trivial,trivial,trivial,trivial⟩

variable {ds es : List BDD} {xs ys vs : List Var} {d : BDD} {v x y : Var}

private theorem atom_split (on : active v (atom x) = true) (b : Bool) :
    cofactor v b (atom x) = .leaf b := by
  have dep := (depends_iff (atom_reduced x) v).mpr (of_decide_eq_true on)
  obtain rfl | hd | hd := (depends_node (atom_reduced x) v).mp dep
  · exact canonical (cofactor_reduced _ _ (atom_reduced _)) trivial
      (fun f => by rw [cofactor_eval _ _ (atom_reduced _)]; simp [atom,eval,assign])
  · obtain ⟨_,ne⟩ := hd; exact (ne rfl).elim
  · obtain ⟨_,ne⟩ := hd; exact (ne rfl).elim

private theorem edge_split (rd : Reduced d) (e : edge d = some (x,y))
    (on : active v d = true) :
    ∃ w, ((v = x ∧ w = y) ∨ (v = y ∧ w = x)) ∧
      cofactor v false d = .leaf false ∧ cofactor v true d = atom w := by
  unfold edge at e
  split at e
  · cases e
    have lt : Before x y := rd.2.2.2.1
    have ne : x ≠ y := by rintro rfl; exact lt.asymm lt
    have dep := (depends_iff rd v).mpr (of_decide_eq_true on)
    have cases' : v = x ∨ v = y := by
      obtain ⟨f,diff⟩ := dep
      by_cases left : v = x
      · exact .inl left
      by_cases right : v = y
      · exact .inr right
      exact False.elim (diff (by simp [eval,assign,Ne.symm left,Ne.symm right]))
    rcases cases' with rfl|rfl
    · refine ⟨y,.inl ⟨rfl,rfl⟩,canonical (cofactor_reduced _ _ rd) trivial ?_,
        canonical (cofactor_reduced _ _ rd) (atom_reduced _) ?_⟩ <;>
        intro f <;> rw [cofactor_eval _ _ rd] <;> simp [atom,eval,assign,Ne.symm ne]
    · refine ⟨x,.inr ⟨rfl,rfl⟩,canonical (cofactor_reduced _ _ rd) trivial ?_,
        canonical (cofactor_reduced _ _ rd) (atom_reduced _) ?_⟩ <;>
        intro f <;> rw [cofactor_eval _ _ rd] <;> simp [atom,eval,assign,ne]
  · contradiction

private theorem paid_support (h : Live ds xs) (mem : d ∈ paid ds xs)
    (dep : Depends d v) : v ∈ xs := by
  induction xs generalizing ds with
  | nil => contradiction
  | cons w ws ih =>
    rcases List.mem_append.mp mem with hd | next
    · exact (h.support _).mpr ⟨_,(List.mem_filter.mp hd).1,dep⟩
    · exact List.mem_cons_of_mem _ (ih h.step next)

private theorem paid_once (h : Live ds xs) : (paid ds xs).Nodup := by
  induction xs generalizing ds with
  | nil => exact List.nodup_nil
  | cons v vs ih =>
    refine List.nodup_append.mpr ⟨h.nd.filter _,ih h.step,?_⟩
    rintro d hd _ mem rfl
    obtain ⟨root,on⟩ := List.mem_filter.mp hd
    have dep := (depends_iff (h.red d root) v).mpr (of_decide_eq_true on)
    exact (List.nodup_cons.mp h.once).1 (paid_support h.step mem dep)

private theorem costs_cover (h : Live ds xs) (en : eligible ds = true) (p : ys.Perm xs) :
    ∃ vs, vs.Sublist xs ∧ covers ds vs = true ∧
      (decisions ds).length + vs.length ≤ problem.cost ds ys := by
  let costs := paid ds ys
  let rest := costs.filter fun d => !ds.contains d
  let labels := rest.filterMap label
  let selected := xs.filter labels.contains
  have roots : (decisions ds).length ≤ (costs.filter ds.contains).length := by
    apply size_le (h.nd.filter _)
    intro d hd
    obtain ⟨mem,node⟩ := List.mem_filter.mp hd
    exact List.mem_filter.mpr ⟨(paid_root (h.perm p) mem node).1,List.contains_iff_mem.mpr mem⟩
  have fresh : selected.length ≤ rest.length := by
    apply Nat.le_trans _ (List.length_filterMap_le label rest)
    apply size_le (h.once.filter _)
    exact fun d hd => List.contains_iff_mem.mp (List.mem_filter.mp hd).2
  refine ⟨selected,List.filter_sublist,List.all_eq_true.mpr ?_,?_⟩
  · intro d hd
    obtain ⟨x,y,e⟩ : ∃ x y, edge d = some (x,y) := by
      obtain ⟨⟨x,y⟩,eq⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp en d hd)
      exact ⟨x,y,eq⟩
    obtain ⟨mem,node⟩ := List.mem_filter.mp hd
    obtain ⟨_,v,_,on,children⟩ := paid_root (h.perm p) mem node
    obtain ⟨w,side,_,eq⟩ := edge_split (h.red d mem) e on
    have pay := children true
    rw [eq] at pay
    have here : atom w ∈ costs := pay rfl
    have miss : atom w ∉ ds := by
      intro hit
      have impossible := List.all_eq_true.mp en _ (List.mem_filter.mpr ⟨hit,show (label (atom w)).isSome = true from rfl⟩)
      contradiction
    have found : w ∈ selected := by
      have dep := (depends_node (atom_reduced w) w).mpr (.inl rfl)
      exact List.mem_filter.mpr ⟨p.subset (paid_support (h.perm p) here dep),
        List.contains_iff_mem.mpr (List.mem_filterMap.mpr
          ⟨atom w,List.mem_filter.mpr ⟨here,by simp [miss]⟩,rfl⟩)⟩
    rcases side with ⟨_,rfl⟩|⟨_,rfl⟩ <;> simp [e,found]
  · have len := (List.filter_append_perm ds.contains costs).length_eq
    rw [List.length_append] at len
    rw [← paid_length,← len]
    exact Nat.add_le_add roots fresh

private theorem on_node (rd : Reduced d) (on : active v d = true) : (label d).isSome := by
  cases d with
  | node => rfl
  | leaf =>
    obtain ⟨f,diff⟩ := (depends_iff rd v).mpr (of_decide_eq_true on)
    exact (diff rfl).elim

private def Last (vs xs : List Var) := xs.Pairwise (fun u w => u ∈ vs → w ∈ vs)

private theorem last_candidate (xs vs : List Var) : Last vs (candidate xs vs) := by
  have outside : ∀ u ∈ xs.filter (fun v => !vs.contains v), u ∉ vs := by
    intro u hu
    simpa using (List.mem_filter.mp hu).2
  have inside : ∀ u ∈ xs.filter vs.contains, u ∈ vs :=
    fun u hu => List.contains_iff_mem.mp (List.mem_filter.mp hu).2
  apply List.pairwise_append.mpr
  refine ⟨?_,?_,fun x hx _ _ mem => (outside x hx mem).elim⟩
  · apply List.Pairwise.imp_of_mem (R := fun _ _ => True) _ (List.pairwise_of_forall fun _ _ => trivial)
    exact fun hx _ _ mem => (outside _ hx mem).elim
  · apply List.Pairwise.imp_of_mem (R := fun _ _ => True) _ (List.pairwise_of_forall fun _ _ => trivial)
    exact fun _ hy _ _ => inside _ hy

/-- After a variable is placed, every new nonterminal child is a
singleton belonging to the selected cover. -/
private theorem paid_subset (h : Live es xs) (hit : covers ds vs = true)
    (last : Last vs xs) (allowed : decisions es ⊆ decisions ds ++ vs.map atom) :
    paid es xs ⊆ decisions ds ++ vs.map atom := by
  induction xs generalizing es with
  | nil => exact List.nil_subset _
  | cons v xs ih =>
    obtain ⟨later,tail⟩ := List.pairwise_cons.mp last
    apply List.append_subset.mpr
    constructor
    · intro d hd
      obtain ⟨mem,on⟩ := List.mem_filter.mp hd
      exact allowed (List.mem_filter.mpr ⟨mem,on_node (h.red _ mem) on⟩)
    apply ih h.step tail
    intro c hc
    obtain ⟨mem,node⟩ := List.mem_filter.mp hc
    obtain ⟨d,hd,b,rfl⟩ := (mem_advance h.red).mp mem
    cases on : active v d with
    | false =>
      rw [cofactor_inactive (h.red _ hd) on b] at node ⊢
      exact allowed (List.mem_filter.mpr ⟨hd,node⟩)
    | true =>
      have root := allowed (List.mem_filter.mpr ⟨hd,on_node (h.red _ hd) on⟩)
      rcases List.mem_append.mp root with hd' | single
      · have covered := List.all_eq_true.mp hit d hd'
        cases e : edge d with
        | none => simp [e] at covered
        | some pair =>
          obtain ⟨x,y⟩ := pair
          have one : x ∈ vs ∨ y ∈ vs := by simpa [e] using covered
          obtain ⟨w,sides,lo,hi⟩ := edge_split (h.red _ hd) e on
          cases b with
          | false => rw [lo] at node; contradiction
          | true =>
            rw [hi] at mem ⊢
            have next := (h.step.support w).mpr
              ⟨_,mem,(depends_node (atom_reduced w) w).mpr (.inl rfl)⟩
            have inCover : w ∈ vs := by
              have either : v ∈ vs ∨ w ∈ vs := by
                rcases sides with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
                · exact one
                · exact one.symm
              exact either.elim (later w next) id
            exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,inCover,rfl⟩))
      · obtain ⟨w,_,rfl⟩ := List.mem_map.mp single
        rw [atom_split on b] at node
        contradiction

theorem upper (h : Live ds xs) (hit : covers ds vs = true) :
    problem.cost ds (candidate xs vs) ≤ (decisions ds).length + vs.length := by
  have live := h.perm (candidate_perm xs vs)
  have bound := size_le (paid_once live)
    (paid_subset live hit (last_candidate xs vs) (List.subset_append_left ..))
  rwa [paid_length,List.length_append,List.length_map] at bound

structure State where
  chosen : Option (List Var) := none
  visits : Nat := 0

def visit (ds : List BDD) (vs : List Var) (s : State) : State :=
  if s.chosen.isSome then s else
    ⟨if covers ds vs then some vs else none,s.visits + 1⟩

def search (ds : List BDD) (xs : List Var) :=
  Sparse.levelsUntil xs (visit ds) {} (fun s => s.chosen.isSome)

structure Report where
  answer : Option Space.Result
  visits : Nat
  deriving Repr

def answer (ds : List BDD) (xs vs : List Var) : Space.Result :=
  let cost := (decisions ds).length + vs.length
  ⟨if cost = count ds then xs else candidate xs vs,cost,0,0⟩

def scan (ds : List BDD) (xs : List Var) : Report :=
  if eligible ds then
    let s := search ds xs
    ⟨s.chosen.map (answer ds xs),s.visits⟩
  else ⟨none,0⟩

private theorem search_levels (ds : List BDD) (xs : List Var) :
    search ds xs = Sparse.levels xs (visit ds) {} := by
  apply Sparse.levelsUntil_eq
  intro ys a hit
  simp [visit,hit]

theorem visits_bound (ds : List BDD) (xs : List Var) :
    (scan ds xs).visits ≤ 2^xs.length := by
  rw [scan]
  split
  · have bound := Sparse.levels_bound xs (visit ds) {} State.visits (by
      intro ys a
      simp only [visit]
      split
      · exact Nat.le_succ _
      · exact Nat.le_refl _)
    simp only [search_levels]
    simpa using bound
  · exact Nat.zero_le _

private def Beats (ds : List BDD) (vs : List Var) (s : State) :=
  covers ds vs = true → ∃ ws, s.chosen = some ws ∧ ws.length ≤ vs.length

private def Stage (ds : List BDD) (xs : List Var) (k : Nat) (s : State) :=
  (∀ ws, s.chosen = some ws → covers ds ws = true ∧ ws.length ≤ k) ∧
    ∀ vs, vs.Sublist xs → vs.length < k → Beats ds vs s

private theorem stage (ds : List BDD) (xs : List Var) :
    Stage ds xs (xs.length+1) (search ds xs) := by
  rw [search_levels]
  apply Sparse.levels_spec xs (visit ds) {} (Stage ds xs) (Beats ds)
  · simp [Stage]
  · intro k ys _ len a ok
    rw [visit]
    split
    · rename_i already
      obtain ⟨ws,hit⟩ := Option.isSome_iff_exists.mp already
      exact ⟨ok,fun _ => ⟨ws,hit,len ▸ (ok.1 ws hit).2⟩,fun _ old => old⟩
    · rename_i none
      have empty : a.chosen = Option.none := by
        cases h : a.chosen with
        | none => rfl
        | some => simp [h] at none
      have keep (zs : List Var) (b : State) (prior : Beats ds zs a) : Beats ds zs b := by
        intro hit
        obtain ⟨ws,eq,_⟩ := prior hit
        rw [empty] at eq
        contradiction
      split
      · rename_i hit
        refine ⟨⟨?_,fun vs sub small => keep vs _ (ok.2 _ sub small)⟩,
          fun _ => ⟨ys,rfl,Nat.le_refl _⟩,fun zs => keep zs _⟩
        intro ws eq
        cases eq
        exact ⟨hit,Nat.le_of_eq len⟩
      · rename_i miss
        exact ⟨⟨by simp,fun vs sub small => keep vs _ (ok.2 _ sub small)⟩,
          fun hit => (miss hit).elim,fun zs => keep zs _⟩
  · intro k _ s ok all
    refine ⟨fun ws hit => ⟨(ok.1 ws hit).1,Nat.le_succ_of_le (ok.1 ws hit).2⟩,?_⟩
    intro vs sub len
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ len) with small|same
    · exact ok.2 _ sub small
    · exact all _ sub same

theorem complete (h : Live ds xs) (en : eligible ds = true) :
    (scan ds xs).answer.isSome = true := by
  obtain ⟨vs,sub,hit,_⟩ := costs_cover h en (.refl xs)
  obtain ⟨ws,found,_⟩ := (stage ds xs).2 vs sub (Nat.lt_succ_of_le sub.length_le) hit
  simp [scan,en,found]

theorem optimal (h : Live ds xs) (sorted : xs.Pairwise Before) {a : Space.Result}
    (found : (scan ds xs).answer = some a) :
    a.order.Perm xs ∧ a.cost = problem.cost ds a.order ∧
      (∀ ys, ys.Perm xs → a.cost ≤ problem.cost ds ys) ∧ a.work = 0 ∧ a.peak = 0 := by
  rw [scan] at found
  split at found
  · rename_i en
    obtain ⟨vs,chosen,rfl⟩ := Option.map_eq_some_iff.mp found
    have ok := stage ds xs
    have up := upper h (ok.1 vs chosen).1
    have least (ys) (p : ys.Perm xs) :
        (decisions ds).length + vs.length ≤ problem.cost ds ys := by
      obtain ⟨ws,sub,hit,low⟩ := costs_cover h en p
      obtain ⟨zs,eq,le⟩ := ok.2 _ sub (Nat.lt_succ_of_le sub.length_le) hit
      rw [chosen] at eq
      cases eq
      exact Nat.le_trans (Nat.add_le_add_left le _) low
    refine ⟨?_,?_,least,rfl,rfl⟩
    · simp only [answer]
      split
      · exact .rfl
      · exact candidate_perm ..
    · simp only [answer]
      split
      · rw [baseline h sorted]
        assumption
      · exact Nat.le_antisymm (least _ (candidate_perm xs vs)) up
  · contradiction

#print axioms upper
#print axioms visits_bound
#print axioms complete
#print axioms optimal

end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Cover
