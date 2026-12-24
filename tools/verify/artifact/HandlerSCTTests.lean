import HandlerSCT
import HandlerSCTWeighted
import HandlerSCTBarrier
import HandlerSCTProbe
import HandlerSCTOrderOracle
import HandlerSCTSingleCompose
import HandlerSCTSingleBound
import HandlerSCTSelectGraph
import HandlerSCTSelectWork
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

-- Four nonterminal roots and the default false terminal. The separate
-- ninth test routes the eight-test component to balanced search.
#guard
  let t := Exact.Barrier.family 8
  let a := Exact.search t
  (Exact.variables t).length == 9 && (Exact.roots t).length == 5 && t.nodeCount == 18 &&
    a.largest == 8 && a.stats.subsets == 0 && a.stats.rolling == 0 &&
    a.work == 12504 && a.order.isPerm (Exact.variables t) && a.cost == 17 &&
    (Exact.arrange t a.order).nodeCount == a.cost && a.cost == (Exact.DP.solve (Exact.roots t)
      (Exact.variables t)).cost

-- Swapping one root keeps the entire node set. The minimum price
-- stays seven, but using either solution on the other input costs eight.
open Exact in
#guard
  let ds := Probe.base 0
  let xs := Probe.variables 0
  let a := Probe.change 0 0 false
  let b := Probe.change 0 0 true
  let p := DP.solve a xs
  let q := DP.solve b xs
  xs.length == 5 && ds.length == 6 && count ds == 8 &&
    (nodes ds).isPerm (nodes a) && (nodes ds).isPerm (nodes b) &&
    p.cost == 7 && q.cost == 7 && problem.cost a q.order == 8 && problem.cost b p.order == 8

-- Supply the prefix oracle by exhaustive enumeration on three tests.
-- Exercise recovery, the initial-order tie and a zero budget.
open Exact in
#guard
  [false,true].all fun b =>
    let ds := Probe.fixed ++ [Probe.bit b]
    let xs := Probe.gate
    let orders := allOrders xs
    let ask := fun front limit => orders.any fun ys =>
      OrderOracle.check ds xs front (ys.drop front.length) limit
    let r := OrderOracle.solve ds xs ask
    r.cost == 5 && r.order.isPerm xs && problem.cost ds r.order == r.cost &&
      r.calls ≤ count ds + 6 && !ask [] 0 && !ask [] r.cost && ask [] (r.cost+1)

open Exact in
#guard
  let xs := Probe.gate
  let ds := xs.map Barrier.atom
  let r := OrderOracle.solve ds xs (fun _ _ => false)
  r.order == xs && r.cost == count ds && r.calls == 1

namespace SingleTests
open Exact

-- Freeze the hypotheses as well as the conclusion. An extra graph
-- implementation or price-checking premise would fail to typecheck.
example : Selector.GraphTime := Selector.graphTime
example : Selector.EncoderTime := Selector.encoderTime
example (hard : SingleTime.SETH SelectBits.sat) (d : Nat) (hd : d ≥ 2) :
    ∃ degree, ¬SingleTime.FastOrderRate SelectBits.query SelectFlag.order degree d :=
  Selector.compact_order hard d hd

-- A base of 199/100, with all polynomial factors allowed.
example (hard : SingleTime.SETH SelectBits.sat) :
    ∃ degree, ¬Selector.FastOrderBase degree 199 100 :=
  Selector.compact_order_base hard 199 100 (by decide)

-- The same clause payment is computed by actual reduced pairs in
-- two different orders. Repeated variables and constants are legal.
private def pays (f : SingleSAT.CNF) (mask : Nat) :=
  let a := fun i => mask.testBit i
  let o := SinglePivot.realize 2 a
  let b := SinglePivot.compile f
  let misses : Int := f.countP fun c => !(c.any (SingleSAT.holds a))
  SingleCosts.total o b.pairs + b.offset == misses &&
    SinglePivot.value o b == misses

#guard
  let f := [[(0,true),(1,false)],[(0,false),(1,true)],[(1,true),(1,false),(1,false)]]
  let b := SinglePivot.compile f
  let scores := (List.range 4).map fun n =>
    SingleCosts.total (SinglePivot.realize 2 (fun i => n.testBit i)) b.pairs + b.offset
  b.pairs.length == 6 && b.offset == -17 && scores == [0,1,1,0] &&
    [[],[[]],f,[(List.replicate 3 (0,true)),[(0,false)]]].all
      (fun cs => (List.range 4).all (pays cs))

-- One positive pair, eight tag values, seven reserved for both
-- data tests. Enumerate all 120 interleavings, including bad ones.
private def tagged : List BDD :=
  let all := (List.range 8).map fun i =>
    [2,3,4].foldr (fun j acc =>
      if i.testBit (j-2) then mk (j,none) (.leaf false) acc else mk (j,none) acc (.leaf false))
      (.leaf true)
  let pos := fun (j : Nat) d => mk (j,none) (.leaf false) d
  let tag := all.headD (.leaf false)
  all ++ (all.drop 1).flatMap (fun h => [pos 0 h, pos 1 h]) ++ [pos 0 (pos 1 tag),pos 0 tag]

#guard
  let xs := (List.range 5).map fun i => (i,none)
  let orders := allOrders xs
  orders.length == 120 && Exact.count tagged == 31 && (DP.solve tagged xs).cost == 30 &&
    orders.all fun order =>
      let cost := Exact.problem.cost tagged order
      let first := (order.take 2).map Prod.fst
      if first == [0,1] then cost == 31 else
      if first == [1,0] then cost == 30 else decide (cost ≥ 32)

-- Padding handles empty inputs. The bound also applies to repeated
-- occurrences, negative literals and empty clauses.
#guard
  let t := SingleSAT.encode [[],[(0,false),(0,true)]]
  let g := SingleCut.graph t
  t.length == 4 && g.length == 312 && (SingleCut.arcs g).eraseDups.length == 624 &&
    SingleCut.threshold t == 224 && (SingleCut.graph []).length == 252

-- Exercise the selector wiring without enumerating the asymptotic
-- code family. This two-word fixture tests both marker polarities.
private def addr (i : Nat) : Var := (i,none)

private def selector : Selector.Bank :=
  { core := [addr 1], j := addr 2, tags := [addr 3], data := [addr 4,addr 0],
    words := [fun _ => false, fun _ => true],
    label := fun _ a => a (addr 0) && a (addr 4), q := 1 }

private def pre := (List.range 4).map addr
private def toyRoot := selector.root [Barrier.atom (addr 4)] (addr 0) pre

#guard
  let all := Selector.cube (pre ++ [addr 4])
  all.length == 32 && all.all fun a =>
    let expected := if a (addr 1) then
      (if a (addr 2) then a (addr 3) else a (addr 0) && a (addr 4))
      else !a (addr 2) && !a (addr 3)
    selector.output a == expected && eval toyRoot a == expected

-- Postorder sharing, variable IDs, explicit child references and raw bits.
#guard
  let tests := pre ++ [addr 4]
  let pool := SelectBits.postorder toyRoot
  let rows := pool.map (SelectBits.describe tests pool)
  let bits := SelectBits.serialize ⟨tests,0,SelectBits.ref pool toyRoot,rows⟩
  pool.length == Exact.count [toyRoot] && pool.length < 10 &&
    SelectBits.decode bits == (toyRoot,tests,0)

#guard
  let f : SingleSAT.CNF := [[],[(0,true)],[],[(0,true)]]
  let marked := SelectFlag.boost f.eraseDups
  SelectBits.readSAT (SelectBits.sat f) == f && marked.length == 5 &&
    SelectFlag.misses marked (fun _ => true) == 1 &&
    SelectFlag.misses marked (fun i => i != 0) == 2 &&
    SelectFlag.misses (SelectFlag.boost [[(0,true)]]) (fun i => i != 0) == 0

-- Two parents share the same child. The child appears once, before
-- both parents, and an oversized marked clause fails the width check.
#guard
  let child := Barrier.atom (addr 3)
  let l := mk (addr 1) child (.leaf false)
  let r := mk (addr 2) (.leaf true) child
  let d := mk (addr 0) l r
  let pool := SelectBits.postorder d
  let table := (Selector.Machine.tokens d).foldl Selector.Machine.process Selector.Machine.emptyTables
  table.1 == [d] && table.2.reverse == pool &&
    pool == [child,l,r,d] && SelectBits.ref pool child == 2 &&
    SelectBits.ref pool d == 5 && (SelectBits.visit [] d).calls == 9 &&
    Selector.graphBits 0 (SelectBits.sat [[(0,false),(0,true),(1,false)]]) == []

-- Actual tag bank and projection for an empty SAT formula.
#guard
  let t := SelectTag.tagged (f := []) (k := 0) (by simp [SingleSAT.Width])
  let a := DP.solve t.ds t.xs
  t.xs.length == 3 && t.ds.length == 12 && a.cost == t.base

end SingleTests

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
  -- At most three tests. A zero budget can only overflow when at
  -- most one test is left. Every such cut must prove the exact price.
  let sparse := Exact.Sparse.run ds xs 0
  let recovered := if !sparse.overflow then true else
    let b := Exact.Cut.scan ds xs sparse
    b.visits ≤ 2^xs.length && b.lower == a.cost && b.cost == a.cost &&
      (Exact.Cut.solve b).isSome && b.cost == size (b.order.map Prod.fst)
  let checked := Exact.Adaptive.solve ds xs
  let m := Exact.count ds
  let b : Exact.Cut.Choice := ⟨xs,m,0⟩
  let roll := Exact.Bellman.run ds xs m (Exact.Adaptive.layerBudget xs.length m)
  let result := Exact.Bellman.answer ds xs b roll
  let tiny := Exact.Bellman.run ds xs m 0
  let limited := Exact.Bellman.answer ds xs b tiny
  roll.visits + 1 == 2^xs.length && !roll.overflow &&
    (result.any fun r => r.order.isPerm xs && r.cost == a.cost && size (r.order.map Prod.fst) == a.cost) &&
    tiny.peak == 0 && (if tiny.overflow then limited.isNone else limited.any (·.cost == a.cost)) &&
    recovered && checked.cost == a.cost && checked.cost == size (checked.order.map Prod.fst) &&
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
-- One stored swap now covers every extension by additional z tests.
private def choiceChain (k : Nat) : BDD :=
  let tail := (List.range k).foldr (fun i hi => mk (i+2,none) (.leaf false) hi) (.leaf true)
  let y := mk (1,none) (.leaf false) (.leaf true)
  mk (0,none) y (mk (1,none) tail (.leaf true))

-- The first pair (x,y) fails to fit a zero budget. Stop immediately
-- after the empty set, 32 singletons and that pair.
#guard
  let ds := [choiceChain 30]
  let s := Exact.Sparse.run ds (Exact.support ds) 0
  s.overflow && s.visits == 34 && s.table.size == 0

#guard [1,2,3,4,5,6].all fun k => sparseCase [choiceChain k] (k+2) 1
#guard
  let ds := [choiceChain 7]
  let xs := Exact.support ds
  let a := Exact.Adaptive.solve ds xs
  a.stats.complete && a.stats.subsets == 512 && a.stats.repairs == 1 &&
    a.work == 0 && a.cost == 9 && a.cost == (Exact.DP.solve ds xs).cost

-- With y later, every nonempty selection of earlier conjuncts together
-- with y and without the last test needs a new last choice.
private def lateChoice (k : Nat) : BDD :=
  let y := mk (k,none) (.leaf false) (.leaf true)
  let z := mk (k+1,none) (.leaf false) (.leaf true)
  (List.range k).foldr (fun i hi => mk (i,none) y hi) (mk (k,none) z (.leaf true))

#guard [1,2,3,4,5,6].all fun k => sparseCase [lateChoice k] (k+2) (2^k-1)

-- The production table fills, but the proof by lower bound suffices.
#guard
  let ds := [lateChoice 7]
  let xs := Exact.support ds
  let a := Exact.Adaptive.solve ds xs
  !a.stats.complete && a.stats.recovered && a.stats.subsets < 512 &&
    a.stats.repairs == 99 && a.work == 0 && a.cost == 9 &&
    a.cost == (Exact.DP.solve ds xs).cost

-- The bridge joins both banks, with 134 inherited exceptions.
#guard sparseCase (banks ++ [bridge]) 9 134

-- All shared slots are copied, except for one strict decrease.
-- The two choice slots select either of two unchanged sources.
-- Composition within one key returns the right call, so saturation
-- cannot introduce new combinations of these alternatives.
private def choiceEdges (k : Nat) (early : Bool) (calls : List (String × Nat × Nat)) :
    List Graph :=
  let base := if early then 0 else 2
  let common := (List.range k).map fun i =>
    if i == 2 then dropAt (base+i) else weak (base+i)
  calls.map fun (name,a,b) =>
    let choices := [weak (base+a),weak (base+b)]
    loop name (if early then common ++ choices else choices ++ common)

private def fourCalls := [("f",0,0),("f",1,0),("g",0,1),("h",0,0)]
private def tightCalls := [("f",0,0),("f",0,1),("f",1,0),("g",0,1),("g",1,0)]
private def looseCalls := [("f",1,1),("g",0,1),("g",1,0),("h",0,0),("h",0,1)]
private def crossCalls := [("f",0,3),("f",1,1),("f",1,3),("g",0,0),("g",3,0)]
private def smallGap := [("f",0,0),("f",1,1),("g",0,1),("g",0,3),("g",1,0)]
private def sevenCalls := [("f",0,0),("f",0,1),("f",1,0),("f",1,1),
  ("g",0,0),("g",0,1),("g",1,0)]

-- Use a tiny, unbounded reference table for these fixtures so we can
-- count *all* mandatory repairs even if the production budget runs out.
-- The old policy recorded every improvement over the input order.
private def closurePrices (gs : List Graph) :
    Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat) := do
  let s ← Dynamic.optimize gs
  guard (sameSet gs (saturate (generators gs)))
  let ds := Exact.roots s.forest.table
  let xs := Exact.support ds
  guard (Exact.Adaptive.connected ds xs)
  let budget := Exact.Adaptive.capacity xs.length (Exact.count ds)
  let full := Exact.Sparse.run ds xs (2^xs.length)
  guard (!full.overflow && full.visits == 2^xs.length)
  let old := Exact.Sparse.levels xs (fun key n =>
    let best := Exact.Sparse.lookup full.table key
    if Exact.Sparse.price ds best < Exact.Sparse.price ds key then n+1 else n) 0
  let lower ← (xs.flatMap fun v =>
    let a := Exact.problem.step ds v
    let rest := xs.erase v
    rest.map fun w =>
      let b := Exact.problem.step a.2 w
      a.1 + b.1 + Exact.problem.bound b.2 (rest.erase w)).min?
  let moved ← (xs.map fun v =>
    let rest := xs.erase v
    min (Exact.problem.cost ds (v :: rest)) (Exact.problem.cost ds (rest ++ [v]))).min?
  let answer := Exact.Sparse.answer ds xs full
  let proof := Exact.Recovery.solve ds xs
  if full.table.size > budget then
    let swapped := xs.any fun v =>
      Exact.problem.cost ds (Exact.Recovery.moveRight v xs) == answer.cost
    guard (proof.isSome == (lower == answer.cost && (moved == answer.cost || swapped)))
  if let some p := proof then guard (p.cost == answer.cost)
  guard (answer.cost == (Exact.arrange s.forest.table answer.order).nodeCount)
  return (Exact.count ds,budget,old,full.table.size,lower,moved,answer.cost)

-- Initial size, budget, old repairs, inherited repairs, two-step bound,
-- best move to either end, exact size. Only the first family fits after
-- inheritance. The second admits a tight move, the third needs the cut.
#guard closurePrices (choiceEdges 5 false fourCalls) == some (11,108,126,2,9,10,10)
#guard closurePrices (choiceEdges 5 false tightCalls) == some (12,117,344,273,11,11,11)
#guard closurePrices (choiceEdges 5 false looseCalls) == some (13,126,234,162,11,13,12)

-- Every test appears in both roots. Swapping the second slot's two
-- alternatives saves a node. Moving all shared slots first still gives
-- a connected graph whose required repairs exceed the storage budget.
#guard closurePrices (choiceEdges 5 false sevenCalls) == some (12,117,295,224,11,12,11)
#guard closurePrices (choiceEdges 6 true sevenCalls) == some (19,200,256,256,12,18,12)

#guard closurePrices (choiceEdges 4 false smallGap) == some (16,153,449,380,10,15,14)

-- Compare the public result with the full DP and a real rebuild.
-- Also run the underlying sparse pass alone, even when projecting
-- away common tests can bypass it entirely.
private def route (gs : List Graph) :
    Option (Nat × Nat × Nat × Nat × Nat × Nat × Nat) := do
  let s ← Dynamic.optimize gs
  guard (sameSet gs (saturate (generators gs)))
  let table := s.forest.table
  let ds := Exact.roots table
  let xs := Exact.support ds
  let a := Exact.search table
  guard (a.stats.subsets == 0 && a.stats.recovered && a.work == 0 && a.stats.projectWork > 0)
  guard (a.cost == (Exact.arrange table a.order).nodeCount)
  guard (a.cost == (Exact.DP.solve ds xs).cost)
  let t := Exact.Sparse.run ds xs (Exact.Adaptive.capacity xs.length (Exact.count ds))
  guard t.overflow
  if let some cheap := Exact.Recovery.solve ds xs then
    guard (a.cost == cheap.cost)
    return (a.cost,t.visits,0,0,0,0,0)
  let b := Exact.Cut.scan ds xs t
  guard (b.lower ≤ a.cost && a.cost ≤ b.cost)
  if let some win := Exact.Cut.solve b then
    guard (a.cost == win.cost)
    return (a.cost,t.visits,t.blocked,b.visits,b.lower,b.cost,0)
  let finish := Exact.Finish.scan ds xs t b
  let some win := finish.answer | none
  guard (win.cost == a.cost)
  return (a.cost,t.visits,t.blocked,b.visits,b.lower,b.cost,finish.visits)

-- Optimum, original visits, first incomplete level, cut visits, lower
-- bound, candidate and additional depth-first expansions when needed.
#guard route (choiceEdges 5 false tightCalls) == some (11,171,0,0,0,0,0)
#guard route (choiceEdges 5 false sevenCalls) == some (11,195,0,0,0,0,0)
#guard route (choiceEdges 5 false looseCalls) == some (12,206,4,126,12,12,0)
#guard route (choiceEdges 6 true looseCalls) == some (13,978,8,45,13,13,0)
#guard route (choiceEdges 4 false crossCalls) == some (11,191,4,210,11,11,0)
#guard route (choiceEdges 4 false smallGap) == some (14,191,4,126,13,14,0)

-- The same five-test problem certifies the 9- and 25-test closures.
#guard [4,20].all fun n =>
  (Dynamic.optimize (choiceEdges n false smallGap)).any fun s =>
    let t := s.forest.table
    let ds := Exact.roots t
    let xs := Exact.support ds
    let a := Exact.search t
    let (mask,bit) := Exact.ProjectOrder.maskFor ds xs
    let es := Exact.Projection.project ds mask bit
    let ys := Exact.support es
    mask.length == n && bit && ys.length == 5 && (Exact.Space.solve es ys).cost == 10 &&
      a.stats.projectWork == 223 && a.stats.projectPeak == 37 && a.work == 0 &&
      a.stats.subsets == 0 && a.cost == 10+n && (Exact.arrange t a.order).nodeCount == a.cost

private def conjunction (is : List Nat) : BDD :=
  (is.mergeSort).foldr (fun i d => mk (i,none) (.leaf false) d) (.leaf true)

private def pathRoots (order : List Nat) : List BDD :=
  (order.zip order.tail).map fun (i,j) => conjunction [i,j]

-- Natural and relabeled paths use disjoint forced children. The old
-- cut on the eleven-variable path finds 15 but can only prove 14.
#guard
  let ds := pathRoots (List.range 11)
  let xs := Exact.support ds
  let s := Exact.Sparse.run ds xs (Exact.Adaptive.capacity xs.length (Exact.count ds))
  let b := Exact.Cut.scan ds xs s
  let a := Exact.Adaptive.solve ds xs
  Exact.Adaptive.connected ds xs && s.overflow && s.blocked == 7 &&
    s.table.size == 231 && s.visits == 1697 && b.visits == 330 &&
    (Exact.Recovery.solve ds xs).isNone && (Exact.Cut.solve b).isNone &&
    b.lower == 14 && b.cost == 15 && b.cost == (Exact.DP.solve ds xs).cost &&
    a.cost == 15 && a.work == 0 && Exact.Adaptive.steps a.stats == 0

#guard [List.range 24,(List.range 64).map (fun i => (32 + 7*i) % 64)].all fun order =>
  let ds := pathRoots order
  let xs := Exact.support ds
  let a := Exact.Adaptive.solve ds xs
  a.stats.recovered && a.cost == order.length - 1 + order.length/2 &&
    a.cost == Exact.problem.cost ds a.order && a.work == 0 && Exact.Adaptive.steps a.stats == 0

-- A matching cannot certify the five-cycle. Its minimum cover has
-- three vertices. No special cases for particular graph sizes.
#guard
  let ds := pathRoots [0,1,2,3,4,0]
  let xs := Exact.support ds
  let a := Exact.Adaptive.solve ds xs
  (Exact.Matching.solve ds xs).isNone && a.stats.coverVisits == 18 &&
    a.stats.subsets == 0 && a.work == 0 && a.cost == 8 &&
    a.cost == (Exact.DP.solve ds xs).cost && Exact.problem.cost ds a.order == 8

-- No early certificate applies. The second sweep improves a real
-- incumbent, then finishes proving that no other order costs less.
#guard
  let ds := [[1,8],[0,3,5,7,8,9],[0,1,2,4,5,6,7,9],[0,1,2,4,5,6,7]].map conjunction
  let xs := Exact.support ds
  let a := Exact.Adaptive.solve ds xs
  let s := Exact.Sparse.run ds xs (Exact.Adaptive.capacity xs.length (Exact.count ds))
  let b := Exact.Cut.scan ds xs s
  b.lower == 12 && b.cost == 14 && a.cost == 13 && a.stats.replay == 252 &&
    a.stats.expanded == 14 && a.work == 0 && a.cost == Exact.problem.cost ds a.order &&
    a.cost == (Exact.DP.solve ds xs).cost

private def ring (n : Nat) (disjunction : Bool) :=
  (List.range n).map fun i =>
    (([i,(i+1)%n,(i+2)%n] : List Nat).mergeSort).foldr
      (fun j d => if disjunction then mk (j,none) d (.leaf true)
                  else mk (j,none) (.leaf false) d) (.leaf (!disjunction))

-- The eleven-test ring has eleven possible savings. The checked
-- conflicts cap simultaneous savings at three. Four grandchildren
-- are also necessary. Compare with the full dynamic program and
-- exercise the prefix route independently of the structural pass.
#guard
  let ds := ring 11 true
  let xs := Exact.support ds
  let a := Exact.Adaptive.solve ds xs
  let b := Exact.Adaptive.prefixes ds xs
  let ps := Exact.Sharing.pool ds (Exact.Clash.choices xs)
  let es := Exact.Sharing.events xs ds ps
  let gs := Exact.Sharing.groups xs es
  es.length == 11 && gs.all (·.length == 3) && Exact.Sharing.covers es gs &&
    Exact.Sharing.exclusive xs ds gs && !Exact.Sharing.covers es gs.tail &&
    (Exact.Sharing.solve ds xs).isSome && a.cost == 23 && a.work == 0 &&
    a.stats.recovered && Exact.Adaptive.steps a.stats == 0 && !a.stats.assignments &&
    a.cost == Exact.problem.cost ds a.order && a.cost == (Exact.DP.solve ds xs).cost &&
    b.stats.subsets == 1382 && b.stats.cutVisits == 462 && b.stats.replay == 462 &&
    b.stats.expanded == 0 && !b.stats.assignments && b.answer.any (·.cost == 23)

#guard [(5,true),(6,false),(7,true),(12,true),(13,false),(21,true)].all fun (n,b) =>
  let ds := ring n b
  let xs := Exact.support ds
  let a := Exact.Adaptive.solve ds xs
  a.cost == 2*n + (if n%3 == 0 then 0 else 1) && a.cost == Exact.problem.cost ds a.order &&
    a.stats.recovered && a.work == 0 && Exact.Adaptive.steps a.stats == 0

-- Four disjoint triples, with a three-way XOR in each triple. A
-- matching can charge only four extra nodes. Cliques force eight.
#guard
  let ds := [(List.range 4).foldr (fun j t =>
    let i := 3*j
    let p := mk (i+2,none) t (.leaf true)
    let q := mk (i+2,none) (.leaf true) t
    mk (i,none) (mk (i+1,none) p q) (mk (i+1,none) q p)) (.leaf false)]
  let xs := Exact.support ds
  let a := Exact.Adaptive.solve ds xs
  (Exact.Disjoint.plan (Exact.Disjoint.paired ds xs) xs).bonus == 8 &&
    a.cost == 20 && a.cost == Exact.problem.cost ds a.order &&
    a.work == 0 && Exact.Adaptive.steps a.stats == 0

-- With the final disjunction ¬x6 ∨ x7 ∨ x8, neither constant mask
-- exposes the XORs. The guided assignment and the independent
-- exhaustive assignment search both certify the same minimum.
#guard
  let tail := mk (6,none) (.leaf true) (mk (7,none) (mk (8,none) (.leaf false) (.leaf true)) (.leaf true))
  let ds := [(List.range 3).foldr (fun i t =>
    mk (2*i,none) (mk (2*i+1,none) t (.leaf true)) (mk (2*i+1,none) (.leaf true) t)) tail]
  let xs := Exact.support ds
  let a := Exact.Adaptive.solve ds xs
  let b := Exact.Adaptive.prefixes ds xs
  (Exact.Disjoint.solve ds xs).isNone && (Exact.Assignments.solve ds xs).any (·.cost == 12) &&
    (Exact.Blocks.solve ds xs).isSome && !a.stats.assignments && Exact.Adaptive.steps a.stats == 0 &&
    b.stats.expanded == 48 && b.answer.any (·.cost == 12) &&
    a.stats.recovered && a.work == 0 && a.cost == 12 && a.cost == (Exact.DP.solve ds xs).cost

private def majorities (n k : Nat) (negative : Bool) :=
  let tail := (List.range (n-3*k)).foldr (fun j t =>
    if negative && j == 0 then mk (3*k+j,none) (.leaf true) t
    else mk (3*k+j,none) t (.leaf true)) (.leaf false)
  [(List.range k).foldr (fun j t =>
    let i := 3*j
    let z := mk (i+2,none) t (.leaf true)
    mk (i,none) (mk (i+1,none) t z) (mk (i+1,none) z (.leaf true))) tail]

-- The original disjunction, a final triple with no tail, a negated
-- literal, and a support larger than one machine word.
#guard [(12,3,false),(18,6,false),(10,2,true),(66,21,false)].all fun (n,k,neg) =>
  let ds := majorities n k neg
  let xs := Exact.support ds
  let groups := Exact.Blocks.segments ds xs
  let a := Exact.Adaptive.solve ds xs
  xs.length == n && (groups.take k).all (·.length == 3) &&
    Exact.Blocks.bound xs (groups.map (Exact.Blocks.measure ds xs)) == n+k &&
    a.cost == n+k && a.cost == Exact.problem.cost ds a.order &&
    a.stats.recovered && a.work == 0 && Exact.Adaptive.steps a.stats == 0

-- Splitting a forest must not send a large certified component
-- back to balanced search. Try both input root orders.
#guard [0,1].all fun offset =>
  let block := majorities 12 3 false
  let other := mk (12,none) (.leaf false) (.leaf true)
  let ds := if offset == 0 then other :: block else block ++ [other]
  let xs := Exact.support ds
  let a := Exact.Adaptive.solve ds xs
  !Exact.Adaptive.connected ds xs && a.largest == 12 && a.cost == 16 &&
    a.cost == Exact.problem.cost ds a.order && a.work == 1

-- An independent earlier test also preserves the right component.
#guard
  let d := ((List.range 10).foldr (fun i (p : BDD × BDD) =>
    (mk (i+1,none) p.1 p.2,mk (i+1,none) p.2 p.1)) (.leaf false,.leaf true)).1
  let ds := [conjunction [0],d]
  let a := Exact.Adaptive.solve ds (Exact.support ds)
  a.largest == 10 && a.work == 1 && a.cost == 20 && a.cost == Exact.problem.cost ds a.order

-- Repeating a projection must never double-charge the same decision.
#guard
  let ds := majorities 12 3 false
  let xs := Exact.support ds
  let p := Exact.Blocks.measure ds xs (xs.take 3)
  p.bonus == 1 && Exact.Blocks.bound xs [p,p] == 13 &&
    (Exact.Blocks.verify ds xs [p.vars,p.vars]).isNone

-- Swapping roots is allowed. Losing a root is not.
#guard
  let x := conjunction [0]
  let y := conjunction [1]
  Exact.Exchange.check [x,y] (0,none) (1,none) &&
    !Exact.Exchange.check [x] (0,none) (1,none) &&
    (Exact.Closed.solve [x,y,conjunction [0,1]] [(0,none),(1,none)]).any (·.cost == 3) &&
    (Exact.Closed.solve [conjunction [0,2],conjunction [1,2]]
      [(0,none),(1,none),(2,none)]).any (·.cost == 3)

-- Both forests have six tests, five roots and ten input nodes.
-- Adding two decisions suffices for the first. The second needs three.
#guard [([[0,1],[0,2],[1,3],[1,4],[0,5]],7),([[0,1],[1,2],[2,3],[3,4],[4,5]],8)].all
    fun (edges,price) =>
  let ds := edges.map conjunction
  let xs := Exact.support ds
  let (a,visits) := Exact.Extras.solve ds xs
  let deeper := Exact.Extras.run ds xs 3
  Exact.Extras.level xs.length xs.length == 2 && visits > 1 && visits ≤ 2^xs.length &&
    (Exact.DP.solve ds xs).cost == price && deeper.cost == price &&
    Exact.problem.cost ds deeper.order == price &&
    (if price == 7 then a.any fun t => t.cost == 7 && Exact.problem.cost ds t.order == 7
     else a.isNone)

-- The standard threshold fills the sparse table. Two levels of
-- lookahead and reusable suffix bounds prove the incumbent is optimal.
#guard
  let ds := Exact.Weighted.forest
  let xs := Exact.support ds
  let a := Exact.Adaptive.solve ds xs
  let s := Exact.Sparse.run ds xs (Exact.Adaptive.capacity xs.length (Exact.count ds))
  let cut := Exact.Cut.scan ds xs s
  let t := (Exact.Finish.start ds xs s cut).dfs
  let stopped := Exact.Refine.search ds 0 (xs.length+1) [] xs {best := cut.toChoice}
  xs == Exact.Weighted.tests && Exact.count ds == 24 && s.overflow && s.blocked == 4 &&
    a.stats.recovered && !a.stats.complete && !a.stats.assignments && a.stats.extras == 0 &&
    a.stats.subsets == 316 && a.stats.repairs == 250 && a.stats.cutVisits == 210 &&
    cut.lower == 11 && cut.cost == 19 && a.stats.replay == 210 && a.stats.expanded == 104 &&
    !t.failed && t.checks == 747 && t.saved.size == 101 && stopped.failed && stopped.saved.isEmpty &&
    a.work == 0 && a.cost == 19 && a.cost == (Exact.DP.solve ds xs).cost &&
    a.order.isPerm xs && Exact.problem.cost ds a.order == a.cost

-- Two tests at each weight, with the first test in each pair negated.
-- There are no interchangeable pairs to prune.
private def alternating (t : Nat) : List Nat → BDD
  | [] => .leaf (t == 0)
  | i :: is =>
    if t == 0 then .leaf true else
      let lo := alternating t is
      let hi := alternating (t-(1+i/2)) is
      if i%2 == 0 then mk (i,none) hi lo else mk (i,none) lo hi

#guard
  let ds := [alternating 5 (List.range 10)]
  let xs := Exact.support ds
  let a := Exact.Adaptive.solve ds xs
  (Exact.Refine.representatives ds xs).length == 10 && a.stats.recovered &&
    a.stats.expanded == 84 && a.work == 0 && a.cost == 17 &&
    a.cost == (Exact.DP.solve ds xs).cost && a.cost == Exact.problem.cost ds a.order

private def signedRamp (t : Nat) : List Nat → BDD
  | [] => .leaf (t == 0)
  | i :: is =>
    if t == 0 then .leaf true else
      let lo := signedRamp t is
      let hi := signedRamp (t - max 1 i) is
      if i%2 == 0 then mk (i,none) hi lo else mk (i,none) lo hi

-- The insufficient layer peaks one key short. The partial table must
-- never certify the incumbent. A complete pass improves it by one.
#guard
  let ds := [signedRamp 7 (List.range 8)]
  let xs := Exact.support ds
  let m := Exact.count ds
  let b : Exact.Cut.Report := ⟨⟨xs,m,0⟩,0⟩
  let cut := Exact.Bellman.run ds xs m 137
  let full := Exact.Bellman.run ds xs m 138
  let stalled : Exact.Refine.Report := ⟨none,2^xs.length⟩
  let out := Exact.Adaptive.rescue ds xs b stalled full
  m == 17 && cut.overflow && cut.visits == 92 && cut.peak ≤ 137 &&
    (Exact.Bellman.answer ds xs b.toChoice cut).isNone &&
    !full.overflow && full.visits == 255 && full.peak == 138 &&
    (Exact.Adaptive.roll ds xs b ⟨out,0⟩).visits == 0 &&
    out.any fun r => r.order.isPerm xs && r.cost == 16 && r.work == 0 &&
      Exact.problem.cost ds r.order == r.cost && r.cost == (Exact.DP.solve ds xs).cost

-- A full suffix table keeps existing entries. A failed branch
-- cannot strengthen its bound. A completed one can update it.
#guard
  let key : List Var := [(0,none),(1,none)]
  let t := Exact.Suffix.save {} 1 key 12 9 false
  let u := Exact.Suffix.save t 1 [(1,none)] 11 10 false
  let v := Exact.Suffix.save u 1 key 12 7 true
  let w := Exact.Suffix.save v 1 key 12 8 false
  w.size == 1 && Exact.Suffix.bound v key == 3 && Exact.Suffix.bound w key == 4 &&
    Exact.Suffix.bound w [(1,none)] == 0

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
    (if largest == 8 then stats.complete && stats.subsets == 256 && stats.repairs == 189 &&
        work == 0 && peak == 0 && whole.work == 4025
     else stats.subsets == 0 && !stats.complete && work < whole.work && peak < whole.peak)

#guard match automaticOrder (include_str "../../../examples/handler-sct.risp") 27 9 8 with
  | .ok true => true
  | _ => false

-- The captured path and callback produce components of five and three tests.
#guard match automaticOrder (include_str "../../../examples/handler-closure-tail.risp") 11 8 5 with
  | .ok true => true
  | _ => false
