import HandlerSCTReorder

/-!
Growth-triggered block sifting. All tests for one logical slot move
together. Generator correlations supply a long-range candidate. A local
search also moves a busy level in the live DAG in either direction.
The score counts distinct decisions across every live root.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD

structure Forest where
  order : Layout
  table : Table

namespace Forest

def Valid (s : Forest) := ValidAt s.order s.table
def Member (s : Forest) := MemberAt s.order s.table
instance (s : Forest) (g : Graph) : Decidable (s.Member g) :=
  inferInstanceAs (Decidable (MemberAt s.order s.table g))

def cost (s : Forest) := s.table.nodeCount

/-- Rebuild in a fresh manager. On a tie keep the original manager
including its memo table. Never change order merely to break a tie. -/
def tryOrder (s : Forest) (q : Layout) : Forest :=
  if s.order = q then s else
  let t := reorder s.order q s.table
  if t.nodeCount < s.cost then ⟨q,t⟩ else s

private def Improved (s t : Forest) : Prop := t = s ∨ t.cost < s.cost

private theorem trial (s : Forest) (q : Layout) (hs : s.Valid) :
    (s.tryOrder q).Valid ∧ Improved s (s.tryOrder q) ∧
    ∀ g, (s.tryOrder q).Member g ↔ s.Member g := by
  simp only [tryOrder]
  split
  · exact ⟨hs,.inl rfl,fun _ => .rfl⟩
  split
  · rename_i cheaper
    exact ⟨(reorder_represents q hs empty_good).valid,.inr cheaper,
      reorder_mem _ _ _ empty_good⟩
  · exact ⟨hs,.inl rfl,fun _ => .rfl⟩

def sift (s : Forest) (orders : List Layout) := orders.foldl tryOrder s

/-- This invariant holds for any finite candidate list, independent
of the heuristics or thresholds that produced it. -/
theorem sift_spec (s : Forest) (orders : List Layout) (hs : s.Valid) :
    (s.sift orders).Valid ∧
    (s.sift orders = s ∨ (s.sift orders).cost < s.cost) ∧
    ∀ g, (s.sift orders).Member g ↔ s.Member g := by
  induction orders generalizing s with
  | nil => exact ⟨hs,.inl rfl,fun _ => .rfl⟩
  | cons q qs ih =>
    obtain ⟨ok,change,mem⟩ := trial s q hs
    obtain ⟨good,more,rest⟩ := ih _ ok
    refine ⟨good,?_,fun g => (rest g).trans (mem g)⟩
    change (s.tryOrder q).sift qs = s ∨ ((s.tryOrder q).sift qs).cost < s.cost
    rcases more with eq | less
    · rw [eq]
      exact change
    · rcases change with eq | lt
      · exact .inr (Nat.lt_of_lt_of_le less (Nat.le_of_eq (congrArg cost eq)))
      · exact .inr (Nat.lt_trans less lt)

end Forest

/-- Slots have matching signatures if the same alternatives agree in
both columns. The origins themselves may differ, e.g. keeping either
of two arguments versus setting both from a common source. -/
private def signature (rows : List (Array Arc)) (i : Nat) : List Nat := Id.run do
  let mut codes : Std.HashMap Arc Nat := ∅
  let mut out := []
  for xs in rows do
    let a := xs[i]?.getD none
    let c := codes.getD a codes.size
    codes := codes.insert a c
    out := c :: out
  return if codes.size < 2 then [] else out

private def together (width : Nat) (rows : List (Array Arc)) : Layout := Id.run do
  if rows.length < 2 then return .natural
  let mut groups : Std.HashMap (List Nat) (List Nat) := ∅
  let mut keys := []
  for i in List.range width do
    let col := signature rows i
    if !col.isEmpty then
      if !groups.contains col then keys := col :: keys
      groups := groups.insert col (i :: groups.getD col [])
  return Layout.arrange (keys.reverse.flatMap fun col => (groups.getD col []).reverse)

structure Plan where
  width : Nat
  hint : Layout

/-- Choose the broadest correlation proposal from comparable call sites.
Its value will be measured against live roots during the search. -/
def plan (edges : List Graph) : Plan := Id.run do
  let mut buckets : Std.HashMap Key (List (Array Arc)) := ∅
  let mut width := 0
  for edge in edges do
    let k := key edge
    buckets := buckets.insert k (edge.arcs.toArray :: buckets.getD k [])
    width := max width k.width
  let mut hint : Layout := .natural
  for k in (edges.map key).eraseDups do
    let proposed := together k.width (buckets.getD k [])
    if proposed.slots.length > hint.slots.length then hint := proposed
  return ⟨width,hint⟩

/-- Measure the number of distinct decision nodes at each physical
level. Break ties by the earliest level for deterministic replay. -/
private def busiest (t : Table) : Nat := Id.run do
  let nodes := t.data.fold (fun seen _ d => collect seen d) (∅ : Std.HashSet BDD)
  let mut weights : Std.HashMap Nat Nat := ∅
  let mut best := 0
  let mut peak := 0
  for d in nodes do
    if let .node v .. := d then
      let n := weights.getD v.1 0 + 1
      weights := weights.insert v.1 n
      if n > peak || (n == peak && v.1 < best) then
        best := v.1
        peak := n
  return best

/-- Bounded local sifting avoids paying for a full scan of all
permutations. Move one block one or two levels in either direction. -/
def nearby (width : Nat) (s : Forest) : List Layout :=
  let hot := busiest s.table
  let slots := (List.range width).map s.order.decode
  let rest := slots.eraseIdx hot
  [hot-1,hot+1,hot-2,hot+2].eraseDups.filterMap fun i =>
    if i < width && i != hot then some (Layout.arrange (rest.insertIdx i (s.order.decode hot)))
    else none

#print axioms Forest.sift_spec
end Risp.HandlerGroup.SizeChange.ROBDD
