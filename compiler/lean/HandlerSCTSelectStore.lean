import HandlerSCTSelectWrap
import HandlerSCTSelectTag

/-! Allocate the enable bit and selector pins in slot zero, after
reserving the first pins for the tag bank. Data starts in slot one. -/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector
open SingleSAT SingleTime SelectTag
variable {f : CNF} {k i n : Nat} {v : Var}

def enable : Var := (0,none)

theorem pins_interval (m : v ∈ pins i n) : ∃ j, i ≤ j ∧ j < i+n ∧ v = pin j := by
  induction n generalizing i with
  | zero => contradiction
  | succ n ih =>
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨i,by omega,by omega,rfl⟩
    obtain ⟨j,l,r,t⟩ := ih m
    exact ⟨j,by omega,by omega,t⟩

private theorem header (t n : Nat) (f : CNF) :
    ((enable :: (pins 0 t ++ pins t n)) ++ dataTests f).Pairwise Before := by
  rw [List.pairwise_append,List.pairwise_cons,List.pairwise_append]
  have pin_after (j : Nat) : Before enable (pin j) :=
    .inr ⟨rfl,show 0 < 2*j+1 by omega⟩
  refine ⟨⟨?_,pins_order ..,pins_order ..,?_⟩,data_order _,?_⟩
  · intro x m
    rcases List.mem_append.mp m with l|l <;>
      obtain ⟨j,_,rfl⟩ := pins_mem l <;> exact pin_after j
  · intro x mx y my
    obtain ⟨i,_,r,rfl⟩ := pins_interval mx
    obtain ⟨j,l,rfl⟩ := pins_mem my
    exact .inr ⟨rfl,show 2*i+1 < 2*j+1 by omega⟩
  intro x mx y my
  left
  have : x.1 = 0 := by
    rcases List.mem_cons.mp mx with rfl|m
    · rfl
    rcases List.mem_append.mp m with l|l <;> obtain ⟨j,_,rfl⟩ := pins_mem l <;> rfl
  rw [this]
  exact data_pos _ _ my

private theorem reorg (z : Var) (ts τ us : List Var) :
    ((z::(ts ++ τ)) ++ us).Perm (τ ++ ((ts ++ us) ++ [z])) := by
  have sw : ((ts ++ τ) ++ us).Perm (τ ++ (ts ++ us)) := by
    rw [← List.append_assoc]
    exact List.perm_append_comm.append_right _
  rw [List.cons_append,← List.append_assoc]
  exact (sw.cons z).trans (show ([z] ++ (τ ++ (ts ++ us))).Perm _ from List.perm_append_comm)

def store (h : Width f k) : Bank.Storage (tagged h).ds (tagged h).xs where
  z := enable
  τ := pins ((demand f k).log2 + 1) (8192 * Bank.scale (tagged h).ds)
  pre := enable :: (tagTests f k ++ pins ((demand f k).log2 + 1) (8192 * Bank.scale (tagged h).ds))
  ys := dataTests f
  live := (tagged h).live
  sat := tagged_sat h
  out := by
    rw [tagged_xs]
    intro m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨i,_,eq⟩ := pins_mem m
      cases eq
    exact Nat.lt_irrefl _ (data_pos _ _ m)
  nd := ordered_nd (pins_order ..)
  order := pins_order ..
  len := pins_length ..
  dis := by
    intro v mv mt
    obtain ⟨j,lo,rfl⟩ := pins_mem mv
    rw [tagged_xs] at mt
    rcases List.mem_append.mp mt with m|m
    · rcases List.mem_append.mp m with m|m
      · obtain ⟨i,_,hi,eq⟩ := pins_interval m
        have : j = i := by simpa [pin] using eq
        omega
      exact Nat.lt_irrefl _ (data_pos _ _ m)
    cases List.mem_singleton.mp m
  hd := List.mem_cons_self
  incl := fun _ m => List.mem_cons_of_mem _ (List.mem_append_right _ m)
  perm := reorg _ _ _ _
  sorted := header _ _ _


theorem store_len (h : Width f k) : (store h).pre.length =
    1 + ((demand f k).log2 + 1) + 8192*Bank.scale (tagged h).ds := by
  change (enable :: (tagTests f k ++ pins _ _)).length = _
  rw [List.length_cons,List.length_append,tagTests,pins_length,pins_length]
  omega

theorem dense (h : Width f k) : SelectBits.Dense (store h).query := by
  intro v m
  have len := (store h).length
  rw [tagged_length] at len
  have mem := (store h).perm.subset m
  change v ∈ pins ((demand f k).log2 + 1) (8192 * Bank.scale (tagged h).ds) ++
    ((tagTests f k ++ dataTests f) ++ [enable]) at mem
  rcases List.mem_append.mp mem with m|m
  · obtain ⟨j,_,hi,rfl⟩ := pins_interval m
    simp [pin]
    omega
  rcases List.mem_append.mp m with m|m
  · rcases List.mem_append.mp m with m|m
    · obtain ⟨j,_,hi,rfl⟩ := pins_interval m
      simp [pin]
      omega
    obtain ⟨_,le,e⟩ := data_range _ _ m
    simp [e]
    omega
  obtain rfl := List.mem_singleton.mp m
  simp [enable]
  omega

open SelectFlag

def instanceOf (h : Width f k) := store (boost_width (SingleCompose.width h))

theorem instance_length (h : Width f k) :
    (instanceOf h).query.tests.length = testCount h := by
  rw [Bank.Storage.length,testCount_eq]
  rfl

theorem compact (k : Nat) :
    ∃ c d, ∀ (f : CNF) (h : Width f k),
      (instanceOf h).query.tests.length ≤ arity f + c*(arity f+2).log2 ∧
      (instanceOf h).query.Compact d := by
  obtain ⟨c,d,b⟩ := final_bounds k
  refine ⟨c,d+d,?_⟩
  intro f h
  obtain ⟨len,space⟩ := b f h
  refine ⟨by rw [instance_length]; exact len,?_⟩
  unfold PolyQuery.Compact
  rw [instance_length,Nat.pow_add]
  have le := (instanceOf h).size
  have headerSize : (instanceOf h).pre.length =
      1 + ((demand (boost f.eraseDups) (k+2)).log2 + 1) +
        8192 * Bank.scale (boosted h).ds := store_len _
  rw [headerSize] at le
  have pos := Nat.two_pow_pos (1 + ((demand (boost f.eraseDups) (k+2)).log2 + 1) +
        8192 * Bank.scale (boosted h).ds)
  apply Nat.le_trans (Nat.le_of_succ_le le)
  apply Nat.mul_le_mul
  · exact Nat.le_trans (Nat.le_add_right _ _) space
  · change count (boosted h).ds + 1 ≤ _
    omega

#print axioms compact
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector
