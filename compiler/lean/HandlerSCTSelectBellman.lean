import HandlerSCTSelectWrap

/-!
A bottom-up selector optimizer. Rows are lists of pairs of a remaining
subset and a choice. Each charge is computed by enumerating truth tables.
The executable recurrence uses no BDD operations, bounds, pruning or hash
tables. The proof compares its exact tie rule with the existing optimizer.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Bellman

open DP

variable {roots ds : List BDD} {vars xs pre : List Var} {fs : List Fn} {f g : Fn} {v : Var}

def truth (vars : List Var) (g : Fn) := (cube vars).map g

def varies (vars : List Var) (v : Var) (g : Fn) : Bool :=
  (cube vars).any fun b => g (assign b v false) != g (assign b v true)

def residuals (fs : List Fn) (pre : List Var) : List Fn :=
  fs.flatMap fun f => (cube pre).map (slice f pre)

def tables (fs : List Fn) (vars pre : List Var) (v : Var) : List (List Bool) :=
  (((residuals fs pre).filter (varies vars v)).map (truth vars)).eraseDups

def past (vars xs : List Var) := vars.filter fun i => !xs.contains i

def charge (fs : List Fn) (vars xs : List Var) (v : Var) :=
  (tables fs vars (past vars xs) v).length

theorem truth_eq (hf : within f vars) (hg : within g vars)
    (eq : truth vars f = truth vars g) : f = g := by
  funext b
  obtain ⟨a,m,e⟩ := cube_all vars b
  exact (hf e).trans (((List.map_inj_left.mp eq) a m).trans (hg e).symm)

theorem varies_iff (w : within g vars) : varies vars v g = true ↔ uses g v := by
  simp only [varies,List.any_eq_true,bne_iff_ne]
  constructor
  · exact fun ⟨a,_,e⟩ => ⟨a,e⟩
  rintro ⟨a,e⟩
  obtain ⟨b,m,agree⟩ := cube_all vars a
  have eq (t) : g (assign a v t) = g (assign b v t) := by
    apply w
    intro i mi
    simp [assign,agree i mi]
  exact ⟨b,m,by rwa [← eq,← eq]⟩

private theorem residual_iff : g ∈ residuals fs pre ↔ ∃ f ∈ fs, ∃ a, g = slice f pre a := by
  constructor
  · intro m
    obtain ⟨f,mf,t⟩ := List.mem_flatMap.mp m
    obtain ⟨a,_,e⟩ := List.mem_map.mp t
    exact ⟨f,mf,a,e.symm⟩
  rintro ⟨f,m,a,rfl⟩
  obtain ⟨b,mb,e⟩ := cube_all pre a
  exact List.mem_flatMap.mpr ⟨f,m,List.mem_map.mpr ⟨b,mb,(slice_eq e f).symm⟩⟩

private theorem residual_within (loc : ∀ f ∈ fs, within f vars)
    (m : g ∈ residuals fs pre) : within g vars := by
  obtain ⟨f,mf,a,rfl⟩ := residual_iff.mp m
  intro x y e
  apply loc f mf
  intro i mi
  simp [mix,e i mi]

private theorem truth_nd (l : List (List Bool)) : l.eraseDups.Nodup := by
  match l with
  | [] => simp
  | d::rest =>
    rw [List.eraseDups_cons,List.nodup_cons]
    exact ⟨by simp [List.mem_eraseDups],truth_nd _⟩
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem tables_eq (loc : ∀ f ∈ fs, within f vars) (pre : List Var) (v : Var) :
    (tables fs vars pre v).length = (layer fs pre v).length := by
  have ok (g) (m : g ∈ layer fs pre v) : within g vars :=
    residual_within loc (residual_iff.mpr (layer_mem.mp m).1)
  apply Nat.le_antisymm
  · rw [← List.length_map (truth vars) (as := layer fs pre v)]
    apply size_le (truth_nd _)
    intro t m
    obtain ⟨g,mg,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp m)
    obtain ⟨h,on⟩ := List.mem_filter.mp mg
    exact List.mem_map_of_mem (layer_mem.mpr ⟨residual_iff.mp h,
      (varies_iff (residual_within loc h)).mp on⟩)
  apply fit (layer_nd ..) (truth vars)
  · intro g m
    obtain ⟨h,on⟩ := layer_mem.mp m
    exact List.mem_eraseDups.mpr (List.mem_map_of_mem
      (List.mem_filter.mpr ⟨residual_iff.mpr h,(varies_iff (ok g m)).mpr on⟩))
  exact fun f mf g mg => truth_eq (ok f mf) (ok g mg)

private theorem tracking (h : Reachable roots vars ds xs) :
    Tracks ds (roots.map eval) (past vars xs) := by
  have eq (a b : Env) :
      (fun v => if v ∈ vars ∧ v ∉ xs then a v else b v) = mix (past vars xs) a b := by
    funext v
    simp [past,mix]
  refine ⟨h.live.nd,h.live.red,?_⟩
  intro g
  constructor
  · rintro ⟨d,m,rfl⟩
    obtain ⟨r,mr,a,e⟩ := h.sound d m
    refine ⟨eval r,List.mem_map_of_mem mr,a,?_⟩
    funext b
    rw [e,slice,← eq]
    rfl
  rintro ⟨f,m,a,rfl⟩
  obtain ⟨r,mr,rfl⟩ := List.mem_map.mp m
  obtain ⟨d,md,e⟩ := h.complete r mr a
  refine ⟨d,md,?_⟩
  funext b
  rw [e,slice,← eq]
  rfl

theorem charge_eq (live : Live roots vars) (h : Reachable roots vars ds xs) (v : Var) :
    charge (roots.map eval) vars xs v = (problem.step ds v).1 := by
  rw [charge,tables_eq (fun _ m => eval_within live m),(tracking h).charge,problem_step]


abbrev Fee := List Var → Var → Nat
abbrev Row := List (List Var × Choice)

def keys : List Var → List (List Var)
  | [] => [[]]
  | v::vs =>
    let smaller := keys vs
    smaller ++ smaller.map (v :: ·)

def groups (vars : List Var) (n : Nat) := (keys vars).filter fun xs => xs.length == n

def get (row : Row) (xs : List Var) : Choice := (row.lookup xs).getD ⟨[],0⟩

def natural (fee : Fee) : List Var → Nat
  | [] => 0
  | v::vs => fee (v::vs) v + natural fee vs

def alternative (fee : Fee) (row : Row) (xs : List Var) (v : Var) : Choice :=
  let sub := get row (xs.erase v)
  ⟨v::sub.order,fee xs v + sub.cost⟩

def improve (best next : Choice) := if next.cost < best.cost then next else best

def sweep (cost : Var → Choice) : List Var → Choice → Choice
  | [], best => best
  | v::vs, best => sweep cost vs (improve best (cost v))

def pick (fee : Fee) (row : Row) (xs : List Var) : Choice :=
  sweep (alternative fee row xs) xs ⟨xs,natural fee xs⟩

/-- Only the previous stage is read. The shared binding outside the map
ensures the previous list is built once. -/
def stage (fee : Fee) (vars : List Var) : Nat → Row
  | 0 => [([],⟨[],0⟩)]
  | n+1 =>
    let prev := stage fee vars n
    (groups vars (n+1)).map fun xs => (xs,pick fee prev xs)

def entry (fee : Fee) (vars xs : List Var) := get (stage fee vars xs.length) xs

def solve (fs : List Fn) (vars : List Var) : Choice := entry (charge fs vars) vars vars

variable {n : Nat} {fee : Fee} {row : Row} {cost : Var → Choice}

theorem keys_mem (sub : xs.Sublist vars) : xs ∈ keys vars := by
  induction sub with
  | slnil => exact List.mem_cons_self
  | cons v _ ih => rw [keys]; exact List.mem_append_left _ ih
  | cons_cons v _ ih => rw [keys]; exact List.mem_append_right _ (List.mem_map_of_mem ih)

theorem keys_length (vars : List Var) : (keys vars).length = 2^vars.length := by
  induction vars with
  | nil => rfl
  | cons v vs ih => simp [keys,ih,Nat.pow_succ,Nat.mul_two]

theorem stage_length (fee : Fee) (vars : List Var) (n : Nat) :
    (stage fee vars n).length ≤ 2^vars.length := by
  cases n with
  | zero => exact Nat.two_pow_pos _
  | succ n =>
    rw [stage,List.length_map,← keys_length]
    exact List.length_filter_le ..

private theorem lookup_eq (ls : List (List Var)) (value : List Var → Choice) (m : xs ∈ ls) :
    (ls.map fun vs => (vs,value vs)).lookup xs = some (value xs) := by
  induction ls with
  | nil => contradiction
  | cons u us ih =>
    by_cases eq : xs = u
    · simp [eq]
    have no : (xs == u) = false := Bool.eq_false_iff.mpr (fun e => eq (beq_iff_eq.mp e))
    rw [List.map_cons,List.lookup_cons,no]
    exact ih ((List.mem_cons.mp m).resolve_left eq)

theorem entry_eq (fee : Fee) (sub : xs.Sublist vars) (len : xs.length = n+1) :
    entry fee vars xs = pick fee (stage fee vars n) xs := by
  have m : xs ∈ groups vars (n+1) := List.mem_filter.mpr ⟨keys_mem sub,beq_iff_eq.mpr len⟩
  rw [entry,len,stage,get,lookup_eq _ _ m]
  rfl

def Prices (roots : List BDD) (vars : List Var) (fee : Fee) :=
  ∀ {ds xs}, Reachable roots vars ds xs → ∀ v ∈ xs, fee xs v = (problem.step ds v).1

theorem natural_eq (prices : Prices roots vars fee) (h : Reachable roots vars ds xs) :
    natural fee xs = problem.cost ds xs := by
  induction xs generalizing ds with
  | nil => rfl
  | cons v vs ih =>
    have next := h.step List.mem_cons_self
    rw [List.erase_cons_head] at next
    rw [natural,prices h _ List.mem_cons_self,ih next,Problem.cost]

private theorem sweep_feasible (all : ∀ v ∈ xs, Feasible ds xs (cost v))
    (vs : List Var) (sub : vs ⊆ xs) (c : Choice) (ok : Feasible ds xs c) :
    Feasible ds xs (sweep cost vs c) := by
  induction vs generalizing c with
  | nil => exact ok
  | cons v vs ih =>
    obtain ⟨m,sub⟩ := List.cons_subset.mp sub
    rw [sweep]
    apply ih sub
    unfold improve
    split
    · exact all v m
    exact ok

private theorem alternative_feasible (prices : Prices roots vars fee)
    (h : Reachable roots vars ds xs) (m : v ∈ xs)
    (prev : Feasible (problem.step ds v).2 (xs.erase v) (get row (xs.erase v))) :
    Feasible ds xs (alternative fee row xs v) := by
  refine ⟨(prev.1.cons v).trans (List.perm_cons_erase m).symm,?_⟩
  simp only [alternative,prices h v m,prev.2,Problem.cost]

theorem entry_feasible (prices : Prices roots vars fee) (h : Reachable roots vars ds xs)
    (len : xs.length = n) : Feasible ds xs (entry fee vars xs) := by
  induction n generalizing ds xs with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp len
    exact ⟨.rfl,rfl⟩
  | succ n ih =>
    rw [entry_eq fee h.sublist len,pick]
    refine sweep_feasible ?_ xs (fun _ m => m) ⟨xs,natural fee xs⟩ ⟨.rfl,natural_eq prices h⟩
    intro v m
    have shorter : (xs.erase v).length = n := by rw [List.length_erase_of_mem m,len]; omega
    have prev := ih (h.step m) shorter
    rw [entry,shorter] at prev
    exact alternative_feasible prices h m prev


/-! Hash-map references occur only in the comparison proof. -/
private def Agree (fee : Fee) (vars : List Var) (w : DP.Work) :=
  ∀ xs c, w.memo[xs]? = some c → c = entry fee vars xs

variable {w : DP.Work} {c : Choice}

private theorem Agree.save (ok : Agree fee vars w) (eq : c = entry fee vars xs) :
    Agree fee vars (DP.save w xs c) := by
  intro ys b hit
  simp only [DP.save,Std.HashMap.getElem?_insert,beq_iff_eq] at hit
  split at hit
  · next same => subst ys; cases hit; exact eq
  exact ok _ _ hit

private theorem freeze (cheap : ∀ v ∈ xs, c.cost ≤ (cost v).cost) :
    sweep cost xs c = c := by
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    rw [sweep,improve,if_neg (Nat.not_lt.mpr (cheap v List.mem_cons_self))]
    exact ih (fun _ m => cheap _ (List.mem_cons_of_mem _ m))

private theorem loop_eq (visit : Var → Choice → DP.Work → Choice × DP.Work)
    (lower : Nat) (bound : ∀ v ∈ xs, lower ≤ (cost v).cost)
    (step : ∀ v ∈ xs, ∀ c w, Agree fee vars w →
      Agree fee vars (visit v c w).2 ∧ improve c (visit v c w).1 = improve c (cost v))
    (vs : List Var) (sub : vs ⊆ xs) (c : Choice) (w : DP.Work) (ok : Agree fee vars w) :
    Agree fee vars (DP.loop visit lower vs c w).2 ∧
      (DP.loop visit lower vs c w).1 = sweep cost vs c := by
  induction vs generalizing c w with
  | nil => exact ⟨ok,rfl⟩
  | cons v vs ih =>
    rw [DP.loop]
    split
    · next low =>
        exact ⟨ok,(freeze (fun i m => Nat.le_trans low (bound i (sub m)))).symm⟩
    obtain ⟨m,tail⟩ := List.cons_subset.mp sub
    obtain ⟨valid,e⟩ := step v m c w ok
    rw [sweep,← e]
    exact ih tail _ _ valid

private theorem run_eq (prices : Prices roots vars fee) (sorted : vars.Pairwise Before)
    (len : xs.length = n) (h : Reachable roots vars ds xs) (ok : Agree fee vars w) :
    Agree fee vars (DP.run n ds xs w).2 ∧ (DP.run n ds xs w).1 = entry fee vars xs := by
  induction n generalizing xs ds w with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp len
    rw [DP.run]
    split
    · exact ⟨ok,ok _ _ (by assumption)⟩
    exact ⟨ok.save (xs := []) (c := ⟨[],0⟩) rfl,rfl⟩
  | succ n ih =>
    rw [DP.run]
    split
    · exact ⟨ok,ok _ _ (by assumption)⟩
    let prev := stage fee vars n
    let score := alternative fee prev xs
    let visit := fun v (c : Choice) (w : DP.Work) =>
      let b := problem.step ds v
      let ys := xs.erase v
      if c.cost ≤ b.1 + problem.bound b.2 ys then
        (c,{w with pruned := w.pruned + 1})
      else
        let child := DP.run n b.2 ys w
        (Choice.mk (v :: child.1.order) (b.1 + child.1.cost),child.2)
    have shorter (v) (m : v ∈ xs) : (xs.erase v).length = n := by
      rw [List.length_erase_of_mem m,len]; rfl
    have feasible (v) (m : v ∈ xs) :
        Feasible (problem.step ds v).2 (xs.erase v) (get prev (xs.erase v)) := by
      have e := entry_feasible prices (h.step m) (shorter v m)
      rw [entry,shorter v m] at e
      exact e
    have bound (v) (m : v ∈ xs) : problem.bound ds xs ≤ (score v).cost := by
      have t := alternative_feasible prices h m (feasible v m)
      exact Nat.le_trans (h.live.bound t.1) (Nat.le_of_eq t.2.symm)
    have step (v) (m : v ∈ xs) (c : Choice) (w : DP.Work) (valid : Agree fee vars w) :
        Agree fee vars (visit v c w).2 ∧ improve c (visit v c w).1 = improve c (score v) := by
      simp only [visit]
      split
      · next low =>
          have t := feasible v m
          have le : c.cost ≤ (score v).cost := by
            simp only [score,alternative,prices h v m,t.2]
            exact Nat.le_trans low (Nat.add_le_add_left ((h.step m).live.bound t.1) _)
          exact ⟨valid,by simp [improve,Nat.not_lt.mpr le]⟩
      obtain ⟨valid',eq⟩ := ih (shorter v m) (h.step m) valid
      rw [entry,shorter v m] at eq
      exact ⟨valid',by simp only [score,alternative,prices h v m,eq,prev]⟩
    obtain ⟨valid,chosen⟩ := loop_eq visit _ bound step xs (fun _ m => m) ⟨xs,count ds⟩ w ok
    have eq : (DP.loop visit (problem.bound ds xs) xs ⟨xs,count ds⟩ w).1 =
        entry fee vars xs := by
      rw [entry_eq fee h.sublist len,pick,natural_eq prices h,
        baseline h.live (sorted.sublist h.sublist)]
      exact chosen
    exact ⟨valid.save eq,eq⟩

theorem solve_eq (h : Live roots vars) (sorted : vars.Pairwise Before) :
    solve (roots.map eval) vars = (DP.solve roots vars).toChoice := by
  have prices : Prices roots vars (charge (roots.map eval) vars) :=
    fun r _ _ => charge_eq h r _
  have init : Agree (charge (roots.map eval) vars) vars {} := by simp [Agree]
  exact (run_eq prices sorted rfl (DP.initial h) init).2.symm

def guard (ds : List BDD) (τ : List Var) := (solve [Bank.testCode ds τ] τ).order

theorem guard_eq (a : Bank.Storage ds xs) : guard ds a.τ = Bank.choose ds a.τ := by
  have first := Bank.load_spec a.live a.out a.sat a.nd a.len a.dis (.refl a.τ)
  have eq := Bank.test_eq first (.refl a.τ)
  have loc := Bank.guard_local (Bank.load ds xs a.z a.τ a.τ)
  rw [first.sel,← eq] at loc
  have rd := Bank.tree_ok (Bank.testCode ds a.τ) a.order (fun _ => false)
  have val : eval (Bank.baseTree ds a.τ) = Bank.testCode ds a.τ := by
    funext b
    exact (rd.2.2 b).trans (loc fun _ m => mix_left m ..)
  have live : Live [Bank.baseTree ds a.τ] a.τ := by
    apply Bank.liveOne (d := Bank.baseTree ds a.τ) rd.1 a.nd
    · rw [val]; exact loc
    intro v m
    rw [val,eq]
    exact Bank.guard_uses first.good (by rwa [first.sel])
  have result := solve_eq live a.order
  rw [List.map_singleton,val] at result
  rw [guard,result]
  rfl

#print axioms solve_eq
#print axioms guard_eq


/-! Bounds for the standalone list recurrence. -/

theorem residual_size (fs : List Fn) (pre : List Var) :
    (residuals fs pre).length = fs.length * 2^pre.length := by
  induction fs with
  | nil => simp [residuals]
  | cons f fs ih =>
    simp only [residuals,List.flatMap_cons,List.length_append,List.length_map,cube_length,
      List.length_cons,Nat.succ_mul] at ih ⊢
    omega

theorem charge_size (fs : List Fn) (vars xs : List Var) (v : Var) :
    charge fs vars xs v ≤ fs.length * 2^vars.length := by
  let l := (residuals fs (past vars xs)).filter (varies vars v)
  calc
    _ ≤ (l.map (truth vars)).length :=
      size_le (truth_nd _) (fun _ m => List.mem_eraseDups.mp m)
    _ ≤ (residuals fs (past vars xs)).length := by
      rw [List.length_map]; exact List.length_filter_le _ _
    _ ≤ _ := by
      rw [residual_size]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (List.length_filter_le _ _))

theorem table_width (t : List Bool) (m : t ∈ tables fs vars pre v) : t.length = 2^vars.length := by
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp (List.mem_eraseDups.mp m)
  rw [truth,List.length_map,cube_length]

private theorem natural_size (fs : List Fn) (vars xs : List Var) :
    natural (charge fs vars) xs ≤ xs.length * (fs.length * 2^vars.length) := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons v vs ih =>
    rw [natural,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (charge_size ..)

private theorem sweep_order (all : ∀ v ∈ xs, (cost v).order.Perm xs) (vs : List Var)
    (sub : vs ⊆ xs) (c : Choice) (good : c.order.Perm xs) :
    (sweep cost vs c).order.Perm xs ∧ (sweep cost vs c).cost ≤ c.cost := by
  induction vs generalizing c with
  | nil => exact ⟨good,Nat.le_refl _⟩
  | cons v vs ih =>
    obtain ⟨m,tail⟩ := List.cons_subset.mp sub
    rw [sweep,improve]
    split
    · next less =>
      obtain ⟨p,q⟩ := ih tail _ (all _ m)
      exact ⟨p,Nat.le_trans q (Nat.le_of_lt less)⟩
    exact ih tail _ good

theorem entry_order (fee : Fee) (sub : xs.Sublist vars) (len : xs.length = n) :
    (entry fee vars xs).order.Perm xs ∧ (entry fee vars xs).cost ≤ natural fee xs := by
  induction n generalizing xs with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp len
    exact ⟨.rfl,Nat.le_refl _⟩
  | succ n ih =>
    rw [entry_eq fee sub len,pick]
    refine sweep_order ?_ xs (fun _ m => m) ⟨xs,natural fee xs⟩ .rfl
    intro v m
    have less : (xs.erase v).length = n := by rw [List.length_erase_of_mem m,len]; rfl
    have perm := (ih (List.erase_sublist.trans sub) less).1
    rw [entry,less] at perm
    exact (perm.cons v).trans (List.perm_cons_erase m).symm

theorem keys_sub (m : xs ∈ keys vars) : xs.Sublist vars := by
  induction vars generalizing xs with
  | nil =>
    obtain rfl := List.mem_singleton.mp m
    exact .slnil
  | cons v vs ih =>
    rw [keys] at m
    rcases List.mem_append.mp m with n|n
    · exact (ih n).cons _
    obtain ⟨ys,t,rfl⟩ := List.mem_map.mp n
    exact (ih t).cons_cons _

theorem stage_item (m : (xs,c) ∈ stage fee vars n) :
    xs.Sublist vars ∧ xs.length = n ∧ c = entry fee vars xs := by
  cases n with
  | zero =>
    have eq : (xs,c) = ([],Choice.mk [] 0) := List.mem_singleton.mp m
    cases eq
    exact ⟨List.nil_sublist _,rfl,rfl⟩
  | succ n =>
    rw [stage] at m
    obtain ⟨ys,my,eq⟩ := List.mem_map.mp m
    cases eq
    obtain ⟨t,e⟩ := List.mem_filter.mp my
    have len := beq_iff_eq.mp e
    exact ⟨keys_sub t,len,(entry_eq fee (keys_sub t) len).symm⟩

theorem stage_size (m : (xs,c) ∈ stage (charge fs vars) vars n) :
    xs.length = n ∧ n ≤ vars.length ∧ c.order.Perm xs ∧
    c.cost ≤ n * (fs.length * 2^vars.length) := by
  obtain ⟨sub,len,rfl⟩ := stage_item m
  obtain ⟨p,le⟩ := entry_order (charge fs vars) sub len
  exact ⟨len,len ▸ sub.length_le,p,len ▸ Nat.le_trans le (natural_size ..)⟩

private theorem keys_nd (nd : vars.Nodup) : (keys vars).Nodup := by
  induction vars with
  | nil => simp [keys]
  | cons v vs ih =>
    obtain ⟨out,ok⟩ := List.nodup_cons.mp nd
    have nd := ih ok
    rw [keys,List.nodup_append]
    refine ⟨nd,mapped nd _ (fun _ _ _ _ e => (List.cons.inj e).2),?_⟩
    intro xs m ys t eq
    obtain ⟨zs,_,rfl⟩ := List.mem_map.mp t
    subst xs
    exact out ((keys_sub m).subset List.mem_cons_self)

private theorem row_nd (nd : vars.Nodup) (fee : Fee) (n : Nat) :
    ((stage fee vars n).map Prod.fst).Nodup := by
  cases n with
  | zero => simp [stage]
  | succ n =>
    rw [stage,List.map_map]
    exact mapped ((keys_nd nd).filter _) _ (fun _ _ _ _ e => e)

private theorem row_mem (ls : List Nat) :
    xs ∈ (ls.flatMap (stage fee vars)).map Prod.fst ↔ xs.Sublist vars ∧ xs.length ∈ ls := by
  constructor
  · intro m
    obtain ⟨⟨xs,c⟩,mc,rfl⟩ := List.mem_map.mp m
    obtain ⟨n,mn,t⟩ := List.mem_flatMap.mp mc
    obtain ⟨sub,len,_⟩ := stage_item t
    exact ⟨sub,len.symm ▸ mn⟩
  rintro ⟨sub,mem⟩
  refine List.mem_map.mpr ⟨(xs,entry fee vars xs),List.mem_flatMap.mpr ⟨_,mem,?_⟩,rfl⟩
  cases len : xs.length with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp len
    exact List.mem_cons_self
  | succ n =>
    rw [stage,entry_eq fee sub len]
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨keys_mem sub,beq_iff_eq.mpr len⟩)

private theorem all_nd (nd : vars.Nodup) (fee : Fee) (ls : List Nat) (once : ls.Nodup) :
    ((ls.flatMap (stage fee vars)).map Prod.fst).Nodup := by
  induction ls with
  | nil => simp
  | cons n ns ih =>
    obtain ⟨out,ok⟩ := List.nodup_cons.mp once
    rw [List.flatMap_cons,List.map_append,List.nodup_append]
    refine ⟨row_nd nd fee n,ih ok,?_⟩
    intro xs m ys t eq
    subst ys
    obtain ⟨⟨xs,c⟩,mc,rfl⟩ := List.mem_map.mp m
    have len := (stage_item mc).2.1
    exact out (len ▸ ((row_mem ns).mp t).2)

/-- Across the entire sweep each subset contributes one choice.
This sum counts the row sizes without retaining all stages. -/
theorem stage_total (nd : vars.Nodup) (fee : Fee) :
    ((List.range (vars.length+1)).map (fun n => (stage fee vars n).length)).sum =
    2^vars.length := by
  let ns := List.range (vars.length+1)
  have eq (xs : List Var) :
      xs ∈ (ns.flatMap (stage fee vars)).map Prod.fst ↔ xs ∈ keys vars := by
    rw [row_mem]
    exact ⟨fun h => keys_mem h.1, fun m => ⟨keys_sub m,
      List.mem_range.mpr (Nat.lt_succ_of_le (keys_sub m).length_le)⟩⟩
  rw [← List.length_flatMap,← List.length_map (f := Prod.fst),← keys_length]
  exact Nat.le_antisymm
    (size_le (all_nd nd fee ns List.nodup_range) (fun _ => (eq _).mp))
    (size_le (keys_nd nd) (fun _ => (eq _).mpr))

/-- Upper bound on truth evaluations in a charge. Each residual uses
at most two probes per assignment for `varies`, and a third for `truth`. -/
def probeSlots (fs : List Fn) (vars xs : List Var) :=
  (residuals fs (past vars xs)).length * (3 * (cube vars).length)

theorem probe_bound (fs : List Fn) (vars xs : List Var) :
    probeSlots fs vars xs ≤ (fs.length * 2^vars.length) * (3 * 2^vars.length) := by
  rw [probeSlots,cube_length,residual_size]
  apply Nat.mul_le_mul_right
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (List.length_filter_le _ _))

/-- The seed score reads one charge per key element. The alternatives
read one each and also perform one list lookup each. -/
def chargeRequests (fee : Fee) (vars : List Var) :=
  ((List.range (vars.length+1)).map (fun n => (stage fee vars n).length * (2*n))).sum

theorem requests_bound (nd : vars.Nodup) (fee : Fee) :
    chargeRequests fee vars ≤ 2^vars.length * (2*vars.length) := by
  have aux (ls : List Nat) (le : ∀ n ∈ ls, n ≤ vars.length) :
      (ls.map (fun n => (stage fee vars n).length * (2*n))).sum ≤
      (ls.map (fun n => (stage fee vars n).length)).sum * (2*vars.length) := by
    induction ls with
    | nil => simp
    | cons n ns ih =>
      simp only [List.map_cons,List.sum_cons,Nat.add_mul]
      exact Nat.add_le_add (Nat.mul_le_mul_left _
        (Nat.mul_le_mul_left _ (le n List.mem_cons_self)))
        (ih (fun i m => le i (List.mem_cons_of_mem _ m)))
  rw [chargeRequests,← stage_total nd fee]
  exact aux _ (fun _ m => Nat.le_of_lt_succ (List.mem_range.mp m))

/-- Replacing the optimizer preserves the complete concrete bank. -/
theorem bank_eq (a : Bank.Storage ds xs) :
    Bank.load ds xs a.z a.τ (guard ds a.τ) = a.bank := by rw [guard_eq a]; rfl

#print axioms requests_bound
#print axioms stage_total
#print axioms stage_size
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector.Bellman
