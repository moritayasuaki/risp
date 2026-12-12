import Lean
import LastUse
import Trace
import Cleanup
import FlowSafety
import Loans
import Lookup

-- The global audit covers every library. Check the exported safety contracts
-- here too so deleting or replacing a theorem cannot shrink the release gate.
open Lean in
run_cmd do
  let required := [
    `Risp.LastUse.step_safe, `Risp.LastUse.last_use_prefix_safety,
    `Risp.LastUse.last_use_safety, `Risp.LastUse.Trace.validator_sound,
    `Risp.LastUse.Trace.legal_return, `Risp.Cleanup.exchange_cleanup_safety,
    `Risp.Cleanup.cleanup_finishes, `Risp.Flow.footprint_overlap,
    `Risp.Flow.graph_prefix_safety, `Risp.Flow.checked_graph_safe,
    `Risp.Flow.dispatch_pin_live, `Risp.Flow.projected_permission,
    `Risp.Loans.checked_loans_safe, `Risp.Loans.live_authorities_compatible,
    `Risp.TypedLookup.decode_encode, `Risp.TypedLookup.public_lookup,
    `Risp.TypedLookup.public_default, `Risp.TypedLookup.lookup_found_iff,
    `Risp.TypedLookup.lookup_missing_iff, `Risp.TypedLookup.earlier_zero_wins,
    `Risp.TypedLookup.found_zero_distinct_from_missing]
  for name in required do
    let some (.thmInfo _) := (← getEnv).find? name
      | throwError "missing theorem {name}"
    let axioms ← collectAxioms name
    let extra := axioms.filter fun a => ![`propext, `Classical.choice, `Quot.sound].contains a
    unless extra.isEmpty do throwError "{name} depends on {extra}"
