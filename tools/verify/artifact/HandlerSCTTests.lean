import HandlerSCT
import HandlerGroupRead
import HandlerSCTSymbolicFamily
import HandlerSCTCompression
import HandlerSCTInterleaved

/-!
Compare exact and dynamically ordered ROBDDs with the fixed checker, concrete
saturation, antichains and products. Check the production path on parsed higher-order programs.
-/
open Risp.HandlerGroup.SizeChange
open Risp.HandlerGroup.SizeChange renaming Sub → weaker

private def weak (i : Nat) : Arc := some (i,false)
private def dropAt (i : Nat) : Arc := some (i,true)

private def loop (name : String) (xs : List Arc) : Graph := ⟨name,name,xs⟩

private def sameSet (expected kept : List Graph) :=
  expected.length == kept.length && expected.all kept.contains

-- Enumerate only small products to compare the factored checker with
-- explicit alternatives. The wide examples below never call this oracle.
private def rows : Symbolic.Domains → List (List Arc)
  | [] => [[]]
  | x :: xs =>
    let rest := rows xs
    x.flatMap fun a => rest.map (a :: ·)

private def points (cs : List Symbolic.Cube) : List Graph :=
  cs.flatMap fun c => (rows c.slots).map (Graph.mk c.src c.dst)

private def dominates (gs : List Graph) (g : Graph) : Bool :=
  gs.any fun h => decide (weaker h g)

-- The result may keep more than the antichain when a set of paths
-- shares a cube. All of its points must be real paths, every minimum
-- must still be present and every original graph must be covered.
private def matchesClosure (full kept : List Graph) (cs : List Symbolic.Cube) : Bool :=
  let expanded := points cs
  expanded.all full.contains && kept.all expanded.contains &&
    full.all fun g => dominates expanded g && Symbolic.covered (Symbolic.point g) cs

-- Remove graphs with a strictly weaker witness only after computing
-- the full cyclic closure. Compare this set to incremental pruning.
private def agreesOptimizations (base : List Graph) : Bool :=
  match optimize base, Anti.optimize base, Symbolic.optimize base, ROBDD.optimize base,
      ROBDD.Dynamic.optimize base, ROBDD.Exact.optimize base with
  | none, none, none, none, none, none => true
  | some full, some kept, some cs, some table, some reordered, some cert =>
    let mins := full.filter fun g =>
      !(full.any fun h => h != g && decide (weaker h g))
    cert.nodeCount ≤ reordered.nodeCount && cert.safe &&
      sameSet mins kept && matchesClosure full kept cs &&
      kept.all (fun g => decide (ROBDD.Member table g)) &&
      match (Frontier.run (ROBDD.generators base)).outcome with
      | none => false
      | some expected => full.all fun g =>
        decide (ROBDD.Member table g) == expected.contains g &&
        decide (reordered.Member g) == expected.contains g &&
        decide (cert.Member g) == expected.contains g
  | _, _, _, _, _, _ => false

private def agrees (base : List Graph) (expected : Bool) : Bool :=
  let full := saturate base
  full.all passes == expected && agreesOptimizations base &&
    match optimize base with
    | none => !expected
    | some result =>
      expected && result.all full.contains &&
        full.all (fun g => g.src != g.dst || result.contains g)

private def cycle : List Graph :=
  [⟨"worker","closure",[none,weak 1,dropAt 0]⟩,
   ⟨"closure","worker",[weak 1,weak 2]⟩]

private def swap := loop "swap" [weak 1,weak 0]
private def rotate := loop "rotate" [weak 1,weak 2,dropAt 0]
private def stalled := loop "stalled" [weak 0]

-- Check the direction of subsumption. Missing arcs allow any refinement.
-- Origins, endpoints and arities must still match for known arcs.
private def progress := loop "stalled" [dropAt 0]
#guard weaker stalled progress
#guard !decide (weaker progress stalled)
#guard weaker (loop "stalled" [none]) progress
#guard !decide (weaker stalled (loop "stalled" [dropAt 1]))
#guard !decide (weaker stalled (loop "stalled" [weak 0,none]))
#guard !decide (weaker stalled ⟨"other","stalled",[weak 0]⟩)
#guard !decide (weaker stalled ⟨"stalled","other",[weak 0]⟩)
#guard agrees [progress] true
#guard agrees [progress,stalled] false
#guard agrees [stalled,progress] false

-- The bad idempotent may disappear under subsumption before the
-- diagonal test. Its weaker representative passes the first check
-- but squaring it erases the remaining arc and exposes a bad loop.
private def hidden := loop "hidden" [weak 0,dropAt 0]
private def witness := loop "hidden" [none,dropAt 0]
#guard weaker witness hidden
#guard compose hidden hidden == hidden && !passes hidden
#guard compose witness witness != witness && passes witness
#guard !passes (compose witness witness)
#guard agrees [witness] false
#guard agrees [hidden,witness] false
#guard agrees [witness,hidden] false
#guard (Anti.run [hidden,witness]).extensions == 1
#guard (Anti.run [witness,hidden]).extensions == 1

-- An empty list and an edge to a leaf do not add identity graphs.
-- A self-call without arguments has an empty, idempotent graph.
#guard agrees [] true
#guard agrees [⟨"start","stop",[]⟩] true
#guard agrees [loop "run" []] false
#guard agrees [loop "run" [none]] false
#guard agrees [stalled] false
#guard agrees [loop "run" [dropAt 0]] true
#guard agrees [swap] false
#guard agrees [rotate] true

-- A strict off-diagonal arc can be fed by a weak fixed point.
-- A missing intermediate slot breaks the arc on the next trip.
#guard agrees [loop "copy" [weak 0,dropAt 0]] false
#guard agrees [loop "missing" [dropAt 3]] false

-- The closure takes a capture before its two explicit arguments.
-- Crossing to another component cannot justify a weak loop there.
#guard agrees cycle true
#guard agrees (cycle ++ [rotate]) true
#guard agrees (cycle ++ [swap]) false
#guard agrees (cycle ++ [⟨"worker","stalled",[dropAt 0]⟩, stalled]) false

-- Each branch alone has a strict diagonal. Losing the other argument
-- allows an alternating execution that continually resets both.
private def fork (keep : Bool) : List Graph :=
  [⟨"run","left",[weak 0,weak 1]⟩, ⟨"run","right",[weak 0,weak 1]⟩,
   ⟨"left","run",[dropAt 0,if keep then weak 1 else none]⟩,
   ⟨"right","run",[if keep then weak 0 else none,dropAt 1]⟩]

#guard agrees (fork true) true
#guard agrees (fork false) false
#guard agrees (fork false).reverse false

-- An output may be unknown, equal to either input, or strictly smaller
-- than either input. Allowing copies gives 625 ordered pairs of graphs.
private def transfers : List Graph :=
  let arcs := [none,weak 0,dropAt 0,weak 1,dropAt 1]
  arcs.flatMap fun a => arcs.map fun b => loop "run" [a,b]

#guard transfers.length == 25
#guard transfers.all fun g => Frontier.check g == passes g
#guard transfers.all fun a => transfers.all fun b =>
  (optimize [a,b]).isSome == (saturate [a,b]).all passes && agreesOptimizations [a,b]

-- Exhaust the products of two domains of at most two choices. Compare
-- the symbolic idempotence test with testing every concrete realization.
private def domains : Symbolic.Domains :=
  let arcs := [none,weak 0,dropAt 0,weak 1,dropAt 1]
  arcs.flatMap fun a => arcs.map fun b => [a,b].eraseDups

#guard domains.all fun x => domains.all fun y =>
  let c : Symbolic.Cube := ⟨"run","run",[x,y]⟩
  Symbolic.check c == (points [c]).all passes

-- Both paths shrink a slot. Mixing their choices would introduce
-- the nondecreasing identity and produce a false rejection.
private def alternatives := [loop "run" [dropAt 0,weak 1],loop "run" [weak 0,dropAt 1]]
private def correlated := Symbolic.pack (alternatives.map Symbolic.point)
private def whole : Symbolic.Cube :=
  ⟨"run","run",[[dropAt 0,weak 0],[dropAt 1,weak 1]]⟩

#guard correlated.length == 2 && sameSet alternatives (points correlated)
#guard correlated.all Symbolic.check && !Symbolic.check whole
#guard !Symbolic.covered whole correlated
#guard agrees alternatives true
#guard agrees (points [whole]) false
#guard (Symbolic.pack ((points [whole]).map Symbolic.point)).length == 1

-- The two branches together cover all target origins up to strictness.
-- Checking them independently, ignoring their correlation, or accepting
-- a different arity or endpoint would get one of these cases wrong.
private def quadrant : Symbolic.Cube :=
  ⟨"run","run",[[dropAt 0,dropAt 1],[dropAt 0,dropAt 1]]⟩
private def strip (i : Nat) : Symbolic.Cube := ⟨"run","run",[[weak i],[weak 0,weak 1]]⟩
#guard Symbolic.covered quadrant [strip 0,strip 1]
#guard !Symbolic.contained quadrant [strip 0,strip 1]
#guard !Symbolic.covered quadrant [strip 0,Symbolic.point (loop "run" [weak 1,weak 0])]
#guard !Symbolic.covered quadrant [strip 0,{strip 1 with dst := "other"}]
#guard !Symbolic.covered quadrant [strip 0,⟨"run","run",[[none],[none],[none]]⟩]
#guard !Symbolic.covered quadrant [strip 0,⟨"run","run",[[none]]⟩]
#guard Symbolic.covered ⟨"run","run",[[]]⟩ []
#guard !Symbolic.covered ⟨"run","run",[]⟩ []

-- Only the final slot distinguishes these branches.
private def wide : Symbolic.Cube :=
  ⟨"run","run",List.replicate 256 [dropAt 0,dropAt 1]⟩
private def half (i : Nat) : Symbolic.Cube :=
  ⟨"run","run",List.replicate 255 [none] ++ [[weak i]]⟩
#guard Symbolic.covered wide [half 0,half 1]
#guard !Symbolic.covered wide [half 1]

-- Count compatible ordered pairs in every full-saturation round,
-- including duplicates and the last round with no additions. Verify
-- the replay against the exact list returned by the reference code.
private def replay : Nat → List Graph → Option (Nat × List Graph)
  | 0, _ => none
  | n+1, gs => do
    let pairs := gs.flatMap fun a => gs.filterMap fun b =>
      if a.dst = b.src then some (compose a b) else none
    let fresh := (pairs.filter fun g => !gs.contains g).eraseDups
    if fresh.isEmpty then return (pairs.length,gs)
    let (count,result) ← replay n (fresh ++ gs)
    return (pairs.length + count,result)

private def work (base : List Graph) : Option (Nat × Nat) := do
  let full := saturate base
  let (count,replayed) ← replay (full.length + 1) base
  guard (replayed == full)
  let stats := run base
  guard (stats.outcome.isSome == full.all passes)
  return (stats.extensions,count)

private def intoCycle (n : Nat) : List Graph :=
  let links := (List.range n).map fun i =>
    Graph.mk (toString i) (toString (i+1)) [weak 0]
  links ++ [⟨toString n,"last",[weak 0]⟩,⟨"last",toString n,[dropAt 0]⟩]

private def repeated := (List.replicate 5 cycle).flatten
private def early := stalled :: cycle ++ [rotate]

-- Each pair gives (optimized path extensions, reference pair attempts).
-- The long prefix vanishes and duplicated edges do not add work.
#guard agreesOptimizations repeated
#guard work [] == some (0,0)
#guard work (intoCycle 20) == some (5,5504)
#guard work cycle == some (13,126)
#guard work repeated == some (13,470)
#guard work (cycle ++ [rotate]) == some (18,172)
#guard work (fork true) == some (30,360)
#guard work (fork false) == some (22,360)

-- An already failing seed stops before any composition. A weak swap
-- needs its square to expose the failing identity.
#guard work early == some (0,176)
#guard work [swap] == some (1,5)
#guard [intoCycle 20, cycle, repeated, cycle ++ [rotate], fork false, early].map
  (fun gs => (Anti.run gs).extensions) == [4,8,8,11,22,0]

-- Each graph always shortens the first argument. Among the n extra
-- arguments, just one shortens. Composing adds the strict positions
-- by set union, so the old closure contains every nonempty subset.
private def mask (n : Nat) (slot : Nat → Arc) : Graph :=
  loop "mask" (dropAt 0 :: (List.range n).map fun i => slot (i+1))

private def singles (n : Nat) : List Graph :=
  (List.range n).map fun j => mask n fun i => if i == j+1 then dropAt i else weak i

private def seed (n : Nat) := mask n weak

-- Both extra graphs initially survive because each needs several
-- strict slots. Their product loses all the extra slots and thus
-- covers even the initial generators.
private def later (n : Nat) : List Graph :=
  singles n ++ [mask n (fun i => if i % 2 == 0 then dropAt i else none),
                mask n (fun i => if i % 2 == 1 then dropAt i else none)]

-- Report (retained graphs, attempted extensions) for the old frontier
-- and then the antichain. Check the exact survivors in every case.
private def growth (base expected : List Graph) : Option ((Nat × Nat) × (Nat × Nat)) := do
  let old := run base
  let new := Anti.run base
  let full ← old.outcome
  let kept ← new.outcome
  guard (sameSet expected kept)
  return ((full.length,old.extensions),(kept.length,new.extensions))

#guard growth (singles 4) (singles 4) == some ((15,60),(4,16))
#guard growth (singles 7) (singles 7) == some ((127,889),(7,49))
#guard growth (singles 8) (singles 8) == some ((255,2040),(8,64))
#guard growth (singles 7 ++ [seed 7]) [seed 7] == some ((128,1024),(1,1))

-- A weaker path may be found early or late in the same batch.
-- Both orders retain the same graph and skip different amounts of work.
#guard growth (later 7) [mask 7 (fun _ => none)] == some ((130,1170),(1,18))
#guard growth (later 7).reverse [mask 7 (fun _ => none)] == some ((130,1170),(1,81))

-- The n + 1 generators produce 2^n incomparable graphs. Check the
-- result of the actual algorithm in both directions against the exact
-- product from HandlerSCTSymbolicFamily. At n = 128, one cube stores
-- 258 alternatives across 130 slots for 2^128 concrete graphs.
private def compresses (n : Nat) : Bool :=
  match Symbolic.optimize (SymbolicFamily.base n) with
  | some [c] =>
    let expected := SymbolicFamily.cube n
    Symbolic.includes c expected && Symbolic.includes expected c &&
      c.slots.length == n + 2 && c.slots.flatten.length == 2 * n + 2
  | _ => false

#guard agrees (SymbolicFamily.base 3) true
#guard [0,1,2,8,32,128].all compresses

-- The same swap, independent flags and deterministic return as the
-- parsed example below. Check a wider variant without expanding it.
private def callbacks (n : Nat) (paired := false) : List Graph :=
  let slots := if paired then 2*n else n
  let call := fun k => Graph.mk "walk" "again"
    (weak 1 :: dropAt 0 :: weak 2 ::
      (List.range slots).map fun i =>
        weak (if k == (if paired then i/2 else i) then 2 else i+3))
  let back := Graph.mk "again" "walk" (((List.range (slots+3)).map weak) ++ [none])
  (List.range (n+1)).map call ++ [back]

#guard (Symbolic.optimize (callbacks 16)).any fun cs => cs.length ≤ 80
#guard (ROBDD.optimize (callbacks 8 true)).any fun t => t.nodeCount ≤ 263

-- Every choice for a pair is correlated. The small cases compare
-- complete sets and canonical roots, including reversed discovery order.
-- The large cases inspect only the shared diagram.
private def paired (n : Nat) : Bool := Id.run do
  let base := Correlated.base n
  let some t := ROBDD.optimize base | return false
  let path := Correlated.graph n 0
  let allOn := Correlated.graph n (2^n-1)
  if t.nodeCount != 6*n+2 || !decide (ROBDD.Member t path) ||
      !decide (ROBDD.Member t allOn) || !t.manager.unique.isEmpty ||
      !t.manager.memo.isEmpty then return false
  if n > 0 && decide (ROBDD.Member t {path with arcs := path.arcs.set 2 (weak 1)}) then
    return false
  if n > 5 then return true
  let some rev := ROBDD.optimize base.reverse | return false
  let some cs := Symbolic.optimize base | return false
  return ROBDD.same t rev && t.root (ROBDD.key path) == Correlated.diagram n &&
    cs.length == 2^n && (List.range (2^n)).all fun x =>
      decide (ROBDD.Member t (Correlated.graph n x))

#guard [0,1,2,3,4,5,16,64].all paired
#guard (ROBDD.optimize (SymbolicFamily.base 32)).any fun t => t.nodeCount == 66

-- Exhaust all Boolean functions of two variables. Compare structural
-- equality after both Apply operations with direct Shannon construction.
open ROBDD in
private def canonicalApply : Bool := Id.run do
  let row := fun (x : Nat) i => mk (1,none) (.leaf (x.testBit i)) (.leaf (x.testBit (i+1)))
  let fn := fun x => mk (0,none) (row x 0) (row x 2)
  let mut m := empty
  for i in [:16] do
    for j in [:16] do
      let a := combine true (fn i) (fn j) m
      let b := combine false (fn i) (fn j) a.2
      if a.1 != fn (i &&& j) || b.1 != fn (i ||| j) then return false
      m := b.2
  return !m.memo.isEmpty && !m.unique.isEmpty

#guard canonicalApply

-- All parsed examples must use size-change inference. Check the
-- concrete reference sizes and compare every symbolic path with them.
open Risp Risp.HandlerGroup in
private def callbackTest (src : String) (rightAlarm := 0) :
    Except String (Nat × Nat × Nat × Nat × Nat × Nat × Nat) := do
  let m ← read (← HandlerExtension.readForms src.toUTF8)
  let some entry := m.defs.find? (·.name == "main") | throw "missing main"
  let sol ← solveRows m entry
  let s := sol.analysis.data
  let base := SizeChange.graphs m s
  let old := SizeChange.run base
  let new := Anti.run base
  let some full := old.outcome | throw "previous frontier rejected"
  let some minima := new.outcome | throw "antichain rejected"
  let some cubes := Symbolic.optimize base | throw "symbolic closure rejected"
  let some fixed := ROBDD.optimize base | throw "fixed order rejected"
  let some table := SizeChange.propose m s | throw "ROBDD closure rejected"
  unless (InputRank.propose m s).isNone do throw "expected size-change fallback"
  let some paths := (Frontier.run (ROBDD.generators base)).outcome | throw "frontier rejected"
  unless full.all (fun g => decide (table.Member g) == paths.contains g) do
    throw "incorrect ROBDD paths"
  if rightAlarm > 0 then
    -- The signal branch copies 'on' to both alarm slots. Restoring just
    -- the second slot to its previous origin must never be possible.
    let some alarm := base.find? (fun g => g.src == "walk" && g.dst == "again" &&
      g.arcs[3]? == some (weak 2) && g.arcs[rightAlarm]? == some (weak 2)) | throw "missing alarm"
    if decide (table.Member {alarm with arcs := alarm.arcs.set rightAlarm (weak rightAlarm)}) then
      throw "split alarm"
  unless matchesClosure full minima cubes do throw "incorrect symbolic paths"
  return (full.length,old.extensions,minima.length,new.extensions,cubes.length,
    fixed.nodeCount,table.nodeCount)

#guard match callbackTest (include_str "../../../examples/handler-antichain.risp") with
  | .ok (257,386,13,21,_,_,_) => true
  | _ => false

-- Flags in the callback are independent. The diagram must compress
-- even paths incomparable under the previous subsumption check.
#guard match callbackTest (include_str "../../../examples/handler-symbolic.risp") with
  | .ok (149,_,128,_,count,84,84) => count ≤ 25
  | _ => false

-- Pairs of lamps can never split, including when a signal overrides a command.
#guard match callbackTest (include_str "../../../examples/handler-correlated.risp") 4 with
  | .ok (149,_,128,_,129,143,143) => true
  | _ => false


-- Same callback with the left and right banks separated. Check the
-- original argument numbers after reordering, including the split query.
#guard match callbackTest (include_str "../../../examples/handler-reordered.risp") 7 with
  | .ok (149,_,128,_,129,666,143) => true
  | _ => false

-- The 64-pair case would require at least 2^64 fixed-order decisions.
-- Only the small instances run the exponential baseline.
private def separated (n : Nat) : Bool := Id.run do
  let base := Separated.base n
  let some state := ROBDD.Dynamic.optimize base | return false
  if state.nodeCount > 6*n+2 || state.forest.order != ROBDD.Layout.interleave n then return false
  if n ≥ 2 && state.improvements == 0 then return false
  let off := Separated.graph n 0
  if !decide (state.Member off) || !decide (state.Member (Separated.graph n (2^n-1))) then
    return false
  if n > 0 && decide (state.Member {off with arcs := off.arcs.set 2 (weak 1)}) then return false
  if n > 5 then return true
  let some old := ROBDD.optimize base | return false
  let f := state.forest
  let back := f.tryOrder .natural
  return back.order == f.order && back.cost == f.cost && old.nodeCount ≥ 2^n &&
    ROBDD.sameAcross .natural old f.order f.table &&
    (List.range (2^n)).all fun x => decide (state.Member (Separated.graph n x))

#guard [0,1,2,3,4,5,16,64].all separated

-- Disable the long-range proposal. Sifting based solely on the busy
-- levels of the live DAG still improves the initial 80-node order.
#guard ((ROBDD.Dynamic.machine ⟨8,.natural⟩).solve (Separated.base 3)).any fun s =>
  s.improvements > 0 && s.nodeCount < 80

-- A late generator breaks the strict diagonal at slot 0. It decreases
-- slot 2 in isolation, but composing with a copy from slot 1 loses that
-- decrease. Reject even though an earlier move reduced the table.
open ROBDD in
private def reorderedFailure : Bool := Id.run do
  let late := loop "f" ([none,none,dropAt 2] ++ List.replicate 5 none)
  let base := Separated.base 3 ++ [late]
  let edges := generators base
  let search := Dynamic.machine (plan edges)
  let after := edges.foldl (fun s a => search.extend a s) search.empty
  return base.all passes && after.improvements > 0 && !search.safe after &&
    (Dynamic.optimize base).isNone && (ROBDD.optimize base).isNone

#guard reorderedFailure

-- Crossing the width of a graph must not turn a dangling origin into
-- a valid weak root. Also check false positives on genuine bad cycles.
open ROBDD in
private def reorderedCycle (g : Graph) : Bool :=
  let raw := extend .natural g start
  [Layout.natural,Layout.arrange [1,0],Layout.arrange [2,1,0],
    Layout.arrange [77,1,0,77]].all fun layout =>
    let moved := reorder .natural layout raw
    decide (MemberAt layout moved g) &&
      sameAcross .natural raw layout moved && allSafe layout moved == passes g

#guard (transfers ++ [loop "run" [weak 2,weak 0],loop "run" [weak 0,weak 2],
  loop "run" [],loop "run" [none]]).all reorderedCycle

-- Insert each variable at every position, independent of the search tree.
open ROBDD in
private def allOrders : List Var → List (List Var)
  | [] => [[]]
  | x :: xs => (allOrders xs).flatMap fun ys =>
      (List.range (ys.length + 1)).map fun i => ys.take i ++ x :: ys.drop i

-- Two keys represent (a ∧ c) ∨ (b ∧ d) and a ∧ c. Grouping all tests
-- for each slot keeps a next to b and c next to d. A better order lets
-- the second root share the entire a ∧ c suffix of the first.
open ROBDD in
private def sharedTable : Table :=
  let edge := fun name i => Graph.mk "a" name [weak i,weak i]
  [edge "b" 0,edge "b" 1,edge "c" 0].foldl (fun t g => extend .natural g t) start

-- Count reachable nodes in every rebuilt table, independently of the
-- residual costs and bounds used by the balanced search.
open ROBDD in
private def exactOrders : Bool :=
  let t := sharedTable
  let a := Exact.search t
  let vars : List Var := [(0,weak 0),(0,weak 1),(1,weak 0),(1,weak 1)]
  let orders := allOrders vars
  let sizes := orders.map fun xs => (xs.map Prod.fst,(Exact.arrange t xs).nodeCount)
  let blocks := sizes.filter fun (slots,_) => slots == [0,0,1,1] || slots == [1,1,0,0]
  orders.eraseDups.length == 24 && orders.contains a.order &&
    t.nodeCount == 7 && blocks.length == 8 && (blocks.map Prod.snd).min? == some 6 &&
    (sizes.map Prod.snd).min? == some a.cost && a.cost == 4 &&
    (Exact.arrange t a.order).nodeCount == a.cost &&
    a.stats.complete && a.stats.subsets == 16 && a.stats.repairs > 0 && a.work == 0 &&
    a.peak ≤ (vars.length+2) * (3 * ((Exact.roots t).length + t.nodeCount)) &&
    Exact.Space.layerEntries 0 a.order (Exact.roots t) ≤
      (vars.length+1) * ((Exact.roots t).length + a.cost)

#guard exactOrders

namespace SubsetTests
open ROBDD

-- A forced suffix has one completion. Preserve the full sequence,
-- including the visitor's order, while skipping infeasible branches.
#guard (List.range 9).all fun n =>
  let xs := (List.range n).map (fun i => (i,none))
  let visit := fun l r acc => (l,r) :: acc
  let k := n/2
  let old := Exact.Space.profile xs k visit []
  let fast := Exact.Space.streamProfile xs k (n-k) visit []
  fast.result == old.result && fast.result == Exact.Space.halves xs visit [] &&
    fast.calls + 1 == 2 * fast.result.length && fast.depth ≤ n+1 &&
    (n != 8 || (fast.result.length == 70 && old.calls == 325 && fast.calls == 139))

-- Parity has the same size in every order. Prefix pruning alone can
-- visit factorially many paths to those same residual functions.
private def parity (n : Nat) : BDD :=
  ((List.range n).foldr (fun i (p : BDD × BDD) =>
    (mk (i,none) p.1 p.2,mk (i,none) p.2 p.1)) (.leaf false,.leaf true)).1

private def reuse (n : Nat) : Bool :=
  let ds := [parity n]
  let xs := Exact.support ds
  let (c,w) := Exact.DP.run n ds xs {}
  c.cost == 2*n-1 && c.order == xs && w.expanded == w.memo.size &&
    w.expanded ≤ 2^n && w.hits > w.expanded && w.pruned > 0 &&
    w.expanded + w.hits + w.pruned ≤ 1 + n * w.expanded

#guard [6,8,10].all reuse

-- No subset cache is needed, even when all orders tie. Keep the
-- memoized solver as an independent reference for the minimum.
#guard [6,8].all fun n =>
  let ds := [parity n]
  let xs := Exact.support ds
  let a := Exact.Space.solve ds xs
  a.order == xs && a.cost == (Exact.DP.solve ds xs).cost &&
    a.peak ≤ (n+2) * (3 * (1 + Exact.count ds)) && a.work ≤ Exact.Space.workBound n

-- With an already tight upper bound the solver skips every partition.
-- No powerset, order enumeration or wide intermediate is needed.
#guard
  let ds := [(List.range 64).foldr (fun i hi => mk (i,none) (.leaf false) hi) (.leaf true)]
  let xs := Exact.support ds
  let a := Exact.Space.solve ds xs
  a.work == 1 && a.peak == 1 && a.order == xs && a.cost == 64
#guard
  let ds := [parity 6]
  let xs := Exact.support ds
  let old := Exact.problem.solve ds xs
  let dp := Exact.DP.solve ds xs
  old.cost == dp.cost && old.visited > dp.expanded + dp.hits

-- Build truth tables directly for every ordering. Count distinct
-- nonterminals without using the optimizer's substitution or cost.
private def truth (mask : Nat) : List Nat → Nat → Nat → BDD
  | [], a, _ => .leaf (mask.testBit a)
  | i :: is, a, j =>
    mk (j,none) (truth mask is a (j+1)) (truth mask is (a + 2^i) (j+1))

private def decisions : BDD → List BDD
  | .leaf _ => []
  | d@(.node _ l r _) => d :: (decisions l ++ decisions r)

private def oracle (ms : List Nat) : Bool :=
  let ds := (ms.map fun m => truth m [0,1,2] 0 0).eraseDups
  let xs := Exact.support ds
  let dp := Exact.DP.solve ds xs
  let size := fun order => (ms.flatMap fun m => decisions (truth m order 0 0)).eraseDups.length
  let orders := [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]]
  let a := Exact.Independent.solve ds xs
  let layer := Exact.Space.assemble 0 a.order ds
  a.order.length == xs.length && a.order.eraseDups.length == xs.length &&
    a.order.all xs.contains && a.cost == size (a.order.map Prod.fst) &&
    (orders.map size).min? == some a.cost && dp.cost == a.cost &&
    (Exact.Space.solve ds xs).cost == a.cost &&
    layer.size == ds.length && Exact.count (ds.map (Exact.Space.lookup layer)) == a.cost

-- Reuse the same variable names across unrelated forests. Their caches
-- must be independent even when their best suffixes differ.
#guard (List.range 256).all fun m => oracle [m] && oracle [m,(91*m+137)%256]

-- Interleave even and odd copies of (a ∧ c) ∨ (b ∧ d) and a ∧ c.
-- Within each copy a good order lets the two roots share a suffix.
-- Different copies share both terminals and no tests.
private def bank (i : Nat) : List BDD :=
  let a : Var := (i,none)
  let b : Var := (i+2,none)
  let c : Var := (i+4,none)
  let d := mk (i+6,none) (.leaf false) (.leaf true)
  let z := mk c (.leaf false) (.leaf true)
  [mk a (mk b (.leaf false) d) (mk b z (mk c d (.leaf true))),
   mk a (.leaf false) z]

private def banks : List BDD := [.leaf false] ++ bank 0 ++ bank 1 ++ [.leaf true]
private def bridge : BDD := mk (0,none) (.leaf false) (mk (1,none) (.leaf false) (.leaf true))

private def components (ds : List BDD) (largest best : Nat) : Bool :=
  let xs := Exact.support ds
  let a := Exact.Independent.solve ds xs
  let whole := Exact.Space.solve ds xs
  let layer := Exact.Space.assemble 0 a.order ds
  a.largest == largest && a.cost == best && a.cost == whole.cost &&
    a.work ≤ 2^(max xs.length (2 * largest)) &&
    Exact.Independent.preprocess xs.length ds xs ≤
      xs.length * Exact.Independent.passBound ds.length xs.length &&
    a.cost == (Exact.DP.solve ds xs).cost && a.order.length == xs.length &&
    xs.all a.order.contains && Exact.count (ds.map (Exact.Space.lookup layer)) == best &&
    (largest == xs.length || (a.work < whole.work && a.peak < whole.peak))

#guard components banks 4 8 && components banks.reverse 4 8

-- A late root depending on one test from each bank joins them.
-- Neither enumeration direction can split the resulting component.
#guard components (banks ++ [bridge]) 8 9 && components (bridge :: banks) 8 9

-- Pair tests across two distant halves. Each XOR needs three nodes in
-- either order. Only the small case runs the whole-forest searches.
private def pairs (n : Nat) : List BDD :=
  (List.range n).map fun i =>
    mk (i,none) (mk (i+n,none) (.leaf false) (.leaf true))
      (mk (i+n,none) (.leaf true) (.leaf false))

#guard components (pairs 3) 2 9
#guard
  let ds := pairs 64
  let xs := Exact.support ds
  let a := Exact.Independent.solve ds xs
  a.order.length == 128 && xs.all a.order.contains && a.largest == 2 &&
    a.cost == 192 && a.work ≤ 64*7 && a.peak ≤ 5
-- Exercise the connected solver directly, including inputs where
-- every canonical prefix is already optimal. Check the returned
-- permutation and its rebuilt nodes against both exact references.
private def sparseCase (ds : List BDD) (best repairs : Nat) : Bool := Id.run do
  let xs := Exact.support ds
  let s := Exact.Sparse.run ds xs repairs
  if s.overflow || s.table.size != repairs || s.visits != 2^xs.length then return false
  let a := Exact.Sparse.answer ds xs s
  let layer := Exact.Space.assemble 0 a.order ds
  return a.order.length == xs.length && xs.all a.order.contains &&
    a.cost == best && Exact.count (ds.map (Exact.Space.lookup layer)) == best &&
    (Exact.Space.solve ds xs).cost == best && (Exact.DP.solve ds xs).cost == best

#guard sparseCase [parity 8] 15 0
#guard
  let xs := List.range 7
  let both := xs.foldr (fun i hi => mk (i,none) (.leaf false) hi) (.leaf true)
  let either := xs.foldr (fun i lo => mk (i,none) lo (.leaf true)) (.leaf false)
  sparseCase [both,either] 13 0

-- Two conjunctions share the penultimate variable. Its two nodes
-- merge only when the other tests all precede it. Exactly one subset,
-- the full support, needs a repair.
private def sharedTest (n : Nat) : List BDD :=
  let left := (List.range (n-1)).foldr (fun i hi => mk (i,none) (.leaf false) hi) (.leaf true)
  let right := mk (n-2,none) (.leaf false) (mk (n-1,none) (.leaf false) (.leaf true))
  [left,right]

#guard [3,5,8].all fun n =>
  let ds := sharedTest n
  let full := Exact.Sparse.run ds (Exact.support ds) 0
  Exact.count ds == n+1 && sparseCase ds n 1 && full.overflow && full.table.size == 0

-- For y ∨ (x ∧ z₁ ∧ … ∧ zₖ), placing x before y costs an extra
-- node on every subset containing both. Swapping them repairs it.
-- The number of exceptions doubles with each extra z.
private def choiceChain (k : Nat) : BDD :=
  let tail := (List.range k).foldr (fun i hi => mk (i+2,none) (.leaf false) hi) (.leaf true)
  let y := mk (1,none) (.leaf false) (.leaf true)
  mk (0,none) y (mk (1,none) tail (.leaf true))

#guard [1,2,3,4,5,6].all fun k => sparseCase [choiceChain k] (k+2) (2^k)
#guard
  let ds := [choiceChain 6]
  let s := Exact.Sparse.run ds (Exact.support ds) 63
  s.overflow && s.table.size == 63

-- The bridge joins both banks. Even the best order needs more than
-- one node per variable on average, reducing 16 nodes to nine.
#guard sparseCase (banks ++ [bridge]) 9 183

-- The production capacity is 9*(10+1) = 99. Overflow must discard
-- the partial table and still find the optimum by balanced search.
#guard
  let ds := [choiceChain 7]
  let xs := Exact.support ds
  let a := Exact.Adaptive.solve ds xs
  !a.stats.complete && a.stats.subsets == 512 && a.stats.repairs == 99 &&
    a.work > 0 && a.cost == 9 && a.cost == (Exact.DP.solve ds xs).cost

end SubsetTests

-- The empty order still produces a successful exact certificate.
#guard match ROBDD.Exact.optimize [] none with
  | some (.exact p before roots work peak largest stats) =>
    p.order.isEmpty && before == 0 && p.table.nodeCount == 0 && p.safe &&
      roots == 1 && work == 1 && peak == 1 && largest == 0 && stats.subsets == 0
  | _ => false

-- The witness passes alone. Its square fails in a later sweep.
#guard Frontier.check witness && (ROBDD.Exact.optimize [witness] none).isNone

-- Include both the composed path and all 22 missing transfers in the
-- membership check. Use unbounded ordering for every safety query.
#guard match ROBDD.Exact.optimize alternatives none with
  | some c@(.exact _ before _ _ _ _ _) =>
    let expected := saturate (ROBDD.generators alternatives)
    expected.length == 3 && c.safe && c.nodeCount ≤ before &&
      transfers.all fun g => decide (c.Member g) == expected.contains g
  | _ => false

-- Check both sides of the automatic threshold on the same parsed group.
open Risp Risp.HandlerGroup in
private def automaticOrder (src : String) (initial best largest : Nat) : Except String Bool := do
  let m ← read (← HandlerExtension.readForms src.toUTF8)
  let some entry := m.defs.find? (·.name == "main") | throw "missing main"
  let sol ← solveRows m entry
  let flow := sol.analysis.data
  let some (.exact p before roots work peak width stats) := SizeChange.propose m flow | return false
  let some (.blocks f) := SizeChange.proposeWith m flow (some 7) | return false
  let ds := ROBDD.Exact.roots f.table
  let whole := ROBDD.Exact.Space.solve ds (ROBDD.Exact.support ds)
  return p.order.length == 8 && before == initial && f.cost == before && width == largest &&
    p.table.nodeCount == best && best == whole.cost && p.safe &&
    work ≤ 2^(max 8 (2 * width)) && peak ≤ 10 * (3 * (roots + before)) &&
    (if largest == 8 then stats.complete && stats.subsets == 256 && stats.repairs == 212 &&
        work == 0 && peak == 0 && whole.work == 4025
     else stats.subsets == 0 && !stats.complete && work < whole.work && peak < whole.peak)

#guard match automaticOrder (include_str "../../../examples/handler-sct.risp") 27 9 8 with
  | .ok true => true
  | _ => false

-- The captured path and callback produce components of five and three tests.
#guard match automaticOrder (include_str "../../../examples/handler-closure-tail.risp") 11 8 5 with
  | .ok true => true
  | _ => false
