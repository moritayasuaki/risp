import Std
import EditorFilterImage

/-!
Linux Restricted Run. The input to the filter is the kernel's seccomp_data
record. Each absolute load reads a 32-bit word at the specified byte offset.
Both supported platforms use the low word of each argument for the checks
below. The proof quantifies over every possible value of each such word.

The hexadecimal image contains eight bytes per instruction for each ABI.
The editor_filter Rust test checks the emitted instructions and their ABI
layout against the same image. Installation and the kernel's implementation
of classic BPF are outside this model.
-/
namespace Risp.EditorFilter

inductive ABI where
  | x86 | arm

structure Table where
  arch : Nat
  read : Nat
  write : Nat
  writev : Nat
  mmap : Nat
  mprotect : Nat
  runtime : List Nat

/-- In order, the unrestricted runtime entries are munmap, brk, mremap,
madvise, exit, exit_group, futex, clock_gettime and getrandom. -/
def table : ABI → Table
  | .x86 => ⟨0xc000003e, 0, 1, 20, 9, 10, [11, 12, 25, 28, 60, 231, 202, 228, 318]⟩
  | .arm => ⟨0xc00000b7, 63, 64, 66, 222, 226, [215, 214, 216, 233, 93, 94, 98, 113, 278]⟩

def allow := 0x7fff0000
def deny := 0x00050001
def kill := 0x80000000

/-- Classic BPF instructions used by the worker. Branch offsets count
instructions to skip after consuming the jump itself. -/
inductive Insn where
  | load (offset : Nat)
  | equal (k yes no : Nat)
  | bitSet (k yes no : Nat)
  | ret (action : Nat)

open Insn

def image (abi : ABI) : List Insn :=
  let t := table abi
  let out := fun n => [equal n 0 5, load 16, equal 1 1 0, equal 2 0 1, ret allow, ret deny]
  [load 4, equal t.arch 1 0, ret kill, load 0,
   equal t.read 0 4, load 16, equal 0 0 1, ret allow, ret deny] ++
  out t.write ++ out t.writev ++
  [equal t.mmap 0 7, load 32, bitSet 4 0 1, ret deny, load 40, bitSet 32 0 1, ret allow, ret deny,
   equal t.mprotect 0 4, load 32, bitSet 4 0 1, ret deny, ret allow] ++
  t.runtime.flatMap (fun n => [equal n 0 1, ret allow]) ++ [ret deny]

/-- A packet maps byte offsets to loaded words. Using all natural numbers
also covers every unsigned 32-bit input, including alternate syscall ABIs. -/
abbrev Packet := Nat → Nat

def execute (p : Packet) : Nat → Nat → List Insn → Nat
  | fuel + 1, _, load off :: rest => execute p fuel (p off) rest
  | fuel + 1, a, equal k yes no :: rest =>
      if a = k then execute p fuel a (rest.drop yes) else execute p fuel a (rest.drop no)
  | fuel + 1, a, bitSet k yes no :: rest =>
      if a &&& k ≠ 0 then execute p fuel a (rest.drop yes) else execute p fuel a (rest.drop no)
  | _ + 1, _, ret action :: _ => action
  | _, _, _ => 0

def words : ABI → List Nat
  | .x86 => x86Image
  | .arm => armImage

/-- Decode a little-endian sock_filter. Unknown opcodes return 0, which
cannot equal ALLOW. The decoded_image theorem checks every instruction. -/
def decode (word : Nat) : Insn :=
  let yes := word / 2^16 % 256
  let no := word / 2^24 % 256
  let k := word / 2^32
  match word % 65536 with
  | 0x20 => load k
  | 0x15 => equal k yes no
  | 0x45 => bitSet k yes no
  | 0x06 => ret k
  | _ => ret 0

theorem decoded_image (abi : ABI) : (words abi).map decode = image abi := by
  cases abi <;> rfl

/-- Execute the bytes shared with the Rust emission test. The number of
instructions bounds the fuel because every jump is strictly forward. -/
def run (abi : ABI) (p : Packet) : Nat :=
  let program := (words abi).map decode
  execute p program.length 0 program

private def runtimeAction (nr : Nat) (calls : List Nat) :=
  calls.foldr (fun call rest => if nr = call then allow else rest) deny

private def decision (t : Table) (p : Packet) :=
  let nr := p 0
  let output := if p 16 = 1 then allow else if p 16 = 2 then allow else deny
  if p 4 = t.arch then
    if nr = t.read then if p 16 = 0 then allow else deny
    else if nr = t.write then output
    else if nr = t.writev then output
    else if nr = t.mmap then
      if p 32 &&& 4 ≠ 0 then deny else if p 40 &&& 32 ≠ 0 then allow else deny
    else if nr = t.mprotect then if p 32 &&& 4 ≠ 0 then deny else allow
    else runtimeAction nr t.runtime
  else kill

/-- Symbolically execute the entire image, including both outcomes of
every jump. No assumptions on the system call, descriptors or flags. -/
private theorem reduce_image (abi : ABI) (p : Packet) :
    run abi p = decision (table abi) p := by
  simp only [run, decoded_image]
  cases abi <;> rfl

private theorem runtime_iff (nr : Nat) (calls : List Nat) :
    runtimeAction nr calls = allow ↔ nr ∈ calls := by
  induction calls with
  | nil => simp [runtimeAction, deny, allow]
  | cons c cs ih =>
    change (if nr = c then allow else runtimeAction nr cs) = allow ↔ _
    by_cases h : nr = c <;> simp [h, ih]

/-- The complete allowlist, independent of instruction order. Loads at
16, 32 and 40 read the low words of arguments 0, 2 and 3 respectively. -/
def authorized (abi : ABI) (p : Packet) : Prop :=
  let t := table abi
  let n := p 0
  p 4 = t.arch ∧ (
    (n = t.read ∧ p 16 = 0) ∨
    ((n = t.write ∨ n = t.writev) ∧ (p 16 = 1 ∨ p 16 = 2)) ∨
    (n = t.mmap ∧ p 32 &&& 4 = 0 ∧ p 40 &&& 32 ≠ 0) ∨
    (n = t.mprotect ∧ p 32 &&& 4 = 0) ∨
    n ∈ t.runtime)

private theorem branch (c : Prop) [Decidable c] (x y : Nat) :
    (if c then x else y) = allow ↔ (c ∧ x = allow) ∨ (¬ c ∧ y = allow) := by
  by_cases h : c <;> simp [h]

/-- The filter admits precisely the listed kernel calls, with the specified
stream directions and memory checks. Every other packet is rejected. -/
theorem allowed_iff (abi : ABI) (p : Packet) :
    run abi p = allow ↔ authorized abi p := by
  rw [reduce_image]
  simp only [decision, branch, runtime_iff, authorized]
  by_cases h : p 0 = (table abi).read ∨ p 0 = (table abi).write ∨
      p 0 = (table abi).writev ∨ p 0 = (table abi).mmap ∨ p 0 = (table abi).mprotect
  · rcases h with h | h | h | h | h <;> cases abi <;>
      simp [table] at h <;> simp [table, h, allow, deny, kill] <;> grind
  · simp only [not_or] at h
    obtain ⟨hr, hw, hv, hm, hp⟩ := h
    simp [hr, hw, hv, hm, hp, allow, deny, kill]

private theorem runtime_range (nr : Nat) (calls : List Nat) :
    runtimeAction nr calls = allow ∨ runtimeAction nr calls = deny := by
  induction calls with
  | nil => exact Or.inr rfl
  | cons c cs ih =>
    by_cases h : nr = c
    · exact Or.inl (by simp [runtimeAction, h])
    · simpa [runtimeAction, h] using ih

/-- Reject a syscall from a different architecture before inspecting its number. -/
theorem wrong_arch (abi : ABI) (p : Packet) (h : p 4 ≠ (table abi).arch) :
    run abi p = kill := by
  simp [reduce_image, decision, h]

/-- Under the selected architecture, every unauthorized packet gets EPERM. -/
theorem denied (abi : ABI) (p : Packet) (same : p 4 = (table abi).arch)
    (h : ¬authorized abi p) : run abi p = deny := by
  have range : run abi p = allow ∨ run abi p = deny := by
    simp only [reduce_image, decision, same, if_true]
    repeat' first | exact Or.inl rfl | exact Or.inr rfl | exact runtime_range _ _ | split
  exact range.resolve_left (fun accepted => h ((allowed_iff abi p).mp accepted))

#print axioms allowed_iff
#print axioms denied
#print axioms wrong_arch
#print axioms decoded_image
end Risp.EditorFilter
