import Std

/-!
The numeric policy used by Restricted Run. Time is process CPU time in
nanoseconds. Memory is measured in bytes. The Lean checker compares the
rendered guard expressions and constants with the Rust module used by the
workers. Correct compilation of Rust, OS counters and limit enforcement
are outside this arithmetic proof.
-/
namespace Risp.EditorBudget

def seconds : Nat := 5
def linuxHard : Nat := 6
def cpuLimit : Nat := seconds * 1000000000
def memory : Nat := 256 * 1024 * 1024
def intervalMs : Nat := 10
def memoryExit : Nat := 123
def cpuExit : Nat := 124
def isolationExit : Nat := 125

/-- The kernel receives only limits at least as restrictive as the inherited ones. -/
def cap (previous requested : Nat) := min previous requested

theorem cap_safe (previous requested : Nat) :
    cap previous requested ≤ previous ∧ cap previous requested ≤ requested :=
  ⟨Nat.min_le_left .., Nat.min_le_right ..⟩

theorem linux_limits (soft hard address : Nat) (ordered : soft ≤ hard) :
    cap soft seconds ≤ 5 ∧ cap hard linuxHard ≤ 6 ∧
    cap soft seconds ≤ cap hard linuxHard ∧ cap address memory ≤ 268435456 := by
  unfold cap seconds linuxHard memory
  omega

theorem mac_limits (soft hard : Nat) :
    cap (cap seconds soft) hard ≤ 5 ∧ cap (cap seconds soft) hard ≤ soft ∧
    cap (cap seconds soft) hard ≤ hard := by
  unfold cap seconds
  omega

/-- A small language for the worker's integer guards. Subtraction on naturals
and Rust's saturating_sub both return zero on underflow. -/
inductive Value where
  | live | growth | footprint | cpu | bytes | bytes64 | ns | zero
  | remaining

structure Inputs where
  live : Nat := 0
  growth : Nat := 0
  footprint : Nat := 0
  cpu : Nat := 0

def Value.eval (v : Inputs) : Value → Nat
  | .live => v.live
  | .growth => v.growth
  | .footprint => v.footprint
  | .cpu => v.cpu
  | .bytes | .bytes64 => memory
  | .ns => cpuLimit
  | .zero => 0
  | .remaining => memory - v.live

def Value.rust : Value → String
  | .live => "live"
  | .growth => "growth"
  | .footprint => "footprint"
  | .cpu => "cpu_ns"
  | .bytes => "MEMORY"
  | .bytes64 => "MEMORY as u64"
  | .ns => "CPU_SECONDS * 1_000_000_000"
  | .zero => "0"
  | .remaining => "MEMORY.saturating_sub(live)"

inductive Guard where
  | le (a b : Value)
  | eq (a b : Value)
  | gt (a b : Value)
  | ge (a b : Value)

def Guard.test (v : Inputs) : Guard → Bool
  | .le a b => decide (a.eval v ≤ b.eval v)
  | .eq a b => decide (a.eval v = b.eval v)
  | .gt a b => decide (a.eval v > b.eval v)
  | .ge a b => decide (a.eval v ≥ b.eval v)

def Guard.rust : Guard → String
  | .le a b => a.rust ++ " <= " ++ b.rust
  | .eq a b => a.rust ++ " == " ++ b.rust
  | .gt a b => a.rust ++ " > " ++ b.rust
  | .ge a b => a.rust ++ " >= " ++ b.rust

def reservations : List Guard := [.le .live .bytes, .le .growth .remaining]
def admits (live growth : Nat) : Bool :=
  reservations.all (Guard.test { live, growth })

inductive Stop where
  | isolation | ram | time

def Stop.code : Stop → Nat
  | .isolation => isolationExit
  | .ram => memoryExit
  | .time => cpuExit

def Stop.rust : Stop → String
  | .isolation => "ISOLATION_EXIT"
  | .ram => "MEMORY_EXIT"
  | .time => "CPU_EXIT"

def watchdog : List (Guard × Stop) :=
  [(.eq .footprint .zero, .isolation), (.gt .footprint .bytes64, .ram), (.ge .cpu .ns, .time)]

def sampleStatus (footprint cpu : Nat) : Nat :=
  let input : Inputs := { footprint, cpu }
  match watchdog.find? (fun rule => rule.1.test input) with
  | none => 0
  | some (_, why) => why.code

private def renderRule (rule : Guard × Stop) :=
  "    if " ++ rule.1.rust ++ " {\n        return " ++ rule.2.rust ++ ";\n    }\n"

/-- The macOS policy is fixed, with no guest-controlled exceptions.
Installation and the meaning of this profile belong to Seatbelt. -/
def macProfile := "(version 1)(deny default (with no-log))"

def rust : String :=
  "//! Checked against the policy rendered by interpreter/lean/EditorBudget.lean.\n" ++
  s!"pub const CPU_SECONDS: u64 = {seconds};\n" ++
  s!"pub const LINUX_HARD_SECONDS: u64 = {linuxHard};\n" ++
  s!"pub const MEMORY: usize = {memory};\n" ++
  s!"pub const SAMPLE_MS: u64 = {intervalMs};\n" ++
  String.join ([Stop.ram, .time, .isolation].map fun why =>
    s!"pub const {why.rust}: i32 = {why.code};\n") ++
  "pub const MAC_PROFILE: &std::ffi::CStr = c\"" ++ macProfile ++ "\";\n" ++
  "\npub fn cap(inherited: u64, requested: u64) -> u64 {\n    inherited.min(requested)\n}\n" ++
  "\npub fn admits(live: usize, growth: usize) -> bool {\n    " ++
  String.intercalate " && " (reservations.map Guard.rust) ++ "\n}\n" ++
  "\npub fn sample_status(footprint: u64, cpu_ns: u64) -> i32 {\n" ++
  String.join (watchdog.map renderRule) ++ "    0\n}\n"

theorem checked_rust_policy : rust = (include_str "../src/repl/limits.rs") := by decide +kernel

theorem widths : memory < 2^32 ∧ cpuLimit < 2^64 := by decide

/-- Any successful compare-and-exchange reserves a representable sum. -/
theorem admits_iff (live growth : Nat) :
    admits live growth = true ↔ live + growth ≤ memory := by
  simp [admits, reservations, Guard.test, Value.eval]
  omega

theorem reservation_no_wrap (live growth : Nat) (h : admits live growth = true) :
    live + growth < 2^32 := Nat.lt_of_le_of_lt ((admits_iff ..).mp h) widths.1

/-- The old allocation is part of the live total. Only positive growth is
reserved. After successful shrinkage the unused bytes are refunded. -/
theorem resize_iff (live old newSize : Nat) (held : old ≤ live) (bounded : live ≤ memory) :
    admits live (newSize - old) = true ↔ live - old + newSize ≤ memory := by
  rw [admits_iff]
  omega

theorem resize_accounting (live old newSize : Nat) (held : old ≤ live) :
    live + (newSize - old) - (old - newSize) = live - old + newSize := by omega

theorem sample_spec (footprint cpu : Nat) :
    sampleStatus footprint cpu =
      if footprint = 0 then isolationExit
      else if footprint > memory then memoryExit
      else if cpu ≥ cpuLimit then cpuExit else 0 := by
  by_cases hz : footprint = 0
  · simp [sampleStatus, watchdog, Guard.test, Value.eval, Stop.code, hz]
  by_cases hm : footprint > memory
  · simp [sampleStatus, watchdog, List.find?, Guard.test, Value.eval, Stop.code, hz, hm]
  by_cases ht : cpu ≥ cpuLimit <;>
    simp [sampleStatus, watchdog, List.find?, Guard.test, Value.eval, Stop.code, hz, hm, ht]

theorem sample_ok (footprint cpu : Nat) :
    sampleStatus footprint cpu = 0 ↔
      0 < footprint ∧ footprint ≤ memory ∧ cpu < cpuLimit := by
  rw [sample_spec]
  unfold memoryExit cpuExit isolationExit
  split
  · omega
  split
  · omega
  split <;> omega

/-- A point sample alone cannot imply a continuous native footprint bound. -/
theorem sample_gap :
    ∃ footprint : Nat → Nat, sampleStatus (footprint 0) 0 = 0 ∧
      sampleStatus (footprint intervalMs) 1 = 0 ∧ footprint 1 > memory := by
  exact ⟨fun t => if t = 1 then memory + 1 else 1, by decide, by decide, by decide⟩

end Risp.EditorBudget
