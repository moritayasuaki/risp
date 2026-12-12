import ContFront
import HostEffects

namespace Risp.ContinuationIO
open ContFront

def sourceText := include_str "continuation-io.risp"

private def sample (m : ContLinear.Module) (pending : Bool) :=
  let w : HostEffects.World :=
    {stdin := HostEffects.lineBytes "line", signalsEnabled := true, pending := pending}
  let r := ContLinear.report HostEffects.handle
    (ContLinear.interpreted m 6 "main" [.str "x"]) w
  (ContLinear.creates 0 r.events, ContLinear.resumes 0 r.events,
    r.state.files "x", r.state.stderr, match r.result with | some (.ok .unit) => true | _ => false)

private def entries : Tables :=
  ⟨[("#lambda2",⟨[0,1], .ret (.host .writeFile 452 (.cons (.place 0 []) (.cons (.place 1 []) .nil)))⟩),
    ("main",⟨[0], .fresh "dispatch" .nil 411 (.cons (.place 0 []) .nil) "#lambda2"⟩)],
   [("send-line",⟨[], .bind 1 (.ret (.host .eprint 57 (.cons (.lit (.str "reading")) .nil)))
       (.resume 85 (.host .readLine 95 .nil))⟩),
    ("dispatch",⟨[], .bind 1 (.ret (.host .signalPending ⟨251,true⟩ .nil))
       (.branch (.place 1 [1,0]) (.resume 314 (.lit (.str "interrupted")))
         (.forward "send-line" .nil))⟩)]⟩

private def image := (tables sourceText.toUTF8).toOption.map Prod.snd

set_option maxRecDepth 50000 in
set_option maxHeartbeats 24000000 in
set_option cbv.maxSteps 16000000 in
private theorem checked : image = some entries := by
  unfold image tables sourceText
  rw [IOReader.read_toUTF8]
  cbv

private theorem prepared : prepare sourceText.toUTF8 = .ok entries.module := by
  have h := checked
  unfold image at h
  unfold prepare elaborate
  cases e : tables sourceText.toUTF8 with
  | error why => rw [e] at h; contradiction
  | ok p =>
    rcases p with ⟨defs,t⟩
    rw [e] at h
    change some t = some entries at h
    cases Option.some.inj h
    rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
set_option cbv.maxSteps 2000000 in
/-- Both signal choices, the captured destination, and the callback output
are checked in the module independently read from the script above. -/
theorem shipped_observations :
    (prepare sourceText.toUTF8).toOption.map (fun m => (sample m false,sample m true)) = some
    ((1,1,some (HostEffects.bytes "line"),HostEffects.lineBytes "reading",true),
     (1,1,some (HostEffects.bytes "interrupted"),[],true)) := by
  rw [prepared]
  cbv

/-- Both executions of the shipped source have the same complete report for
every path, input, signal schedule, host reply and control observer. -/
theorem shipped_program : ∃ m, prepare sourceText.toUTF8 = .ok m ∧
    ∀ (path : String) (fuel : Nat) (host : IOEffects.Handler σ) (s : σ) (control : ContLinear.ControlObserver σ),
      ContLinear.report host (ContLinear.compiled m fuel "main" [.str path]) s control =
      ContLinear.report host (ContLinear.interpreted m fuel "main" [.str path]) s control := by
  exact ⟨entries.module, prepared, fun _ _ _ _ _ => ContLinear.observed_reports_agree ..⟩

#print axioms shipped_observations
#print axioms shipped_program

end Risp.ContinuationIO
