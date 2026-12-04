import Std

namespace Risp.Flow

/-- A resolved owner root and its path through pair fields. -/
structure Place where
  root : Nat
  fields : List Bool
  deriving DecidableEq, Repr

def Within (small big : Place) : Prop :=
  small.root = big.root ∧ big.fields <+: small.fields

def Overlap (a b : Place) : Prop := Within a b ∨ Within b a

theorem within_trans {a b c : Place} (ab : Within a b) (bc : Within b c) : Within a c :=
  ⟨ab.1.trans bc.1, bc.2.trans ab.2⟩

theorem common_leaf_overlaps {a b l : Place} (la : Within l a) (lb : Within l b) :
    Overlap a b := by
  rcases List.prefix_or_prefix_of_prefix la.2 lb.2 with ab | ba
  · exact Or.inr ⟨lb.1.symm.trans la.1, ab⟩
  · exact Or.inl ⟨la.1.symm.trans lb.1, ba⟩

/-- Views may narrow their dynamic referent. A conflict there implies overlap of
the conservative static footprints used by the checker. -/
theorem footprint_overlap {a b p q : Place} (ap : Within a p) (bq : Within b q)
    (conflict : Overlap a b) : Overlap p q := by
  cases conflict with
  | inl ab => exact common_leaf_overlaps ap (within_trans ab bq)
  | inr ba => exact common_leaf_overlaps (within_trans ba ap) bq

/-- A normalized memory event. The address universe 'L' indexes ground leaves
of all roots. Payloads installed by an exchange cover each leaf of that place. -/
inductive MemOp (L W : Type) where
  | idle
  | read (p : Place)
  | move (p : Place)
  | replace (p : Place) (new : L → W)
  | assignRoot (root : Nat) (new : L → W)

def covers (address : L → Place) (p : Place) (l : L) : Bool :=
  (address l).root == p.root && p.fields.isPrefixOf (address l).fields

def needs (address : L → Place) (op : MemOp L W) (l : L) : Prop :=
  match op with
  | .read p | .move p | .replace p _ => covers address p l = true
  | .idle | .assignRoot .. => False

def transfer (addr : L → Place) (before : L → Prop) (op : MemOp L W) (l : L) : Prop :=
  match op with
  | .idle | .read _ => before l
  | .move p => before l ∧ covers addr p l = false
  | .replace p _ => before l ∨ covers addr p l = true
  | .assignRoot root _ => before l ∨ (addr l).root = root

abbrev Store (L W : Type) := L → Option W

/-- Reads and moves of incomplete places fault. A replacement requires an old
value. Assignment can repair any combination of holes in the owned root. -/
inductive MemStep (addr : L → Place) : MemOp L W → Store L W → Store L W → Prop where
  | idle : MemStep addr .idle s s
  | read (available : ∀ l, covers addr p l = true → ∃ w, s l = some w) :
      MemStep addr (.read p) s s
  | move (available : ∀ l, covers addr p l = true → ∃ w, s l = some w) :
      MemStep addr (.move p) s (fun l => if covers addr p l then none else s l)
  | replace (available : ∀ l, covers addr p l = true → ∃ w, s l = some w) :
      MemStep addr (.replace p vs) s (fun l => if covers addr p l then some (vs l) else s l)
  | assign : MemStep addr (.assignRoot r vs) s (fun l => if (addr l).root = r then some (vs l) else s l)

def Present (before : L → Prop) (s : Store L W) : Prop := ∀ l, before l → ∃ w, s l = some w

theorem memory_progress {op : MemOp L W} {addr : L → Place} {s : Store L W}
    (ok : Present before s) (typed : ∀ l, needs addr op l → before l) :
    ∃ t, MemStep addr op s t := by
  cases op with
  | idle => exact ⟨_, .idle⟩
  | read p => exact ⟨_, .read (fun l hl => ok l (typed l hl))⟩
  | move p => exact ⟨_, .move (fun l hl => ok l (typed l hl))⟩
  | replace p vs => exact ⟨_, .replace (fun l hl => ok l (typed l hl))⟩
  | assignRoot r vs => exact ⟨_, .assign⟩

theorem memory_preservation {op : MemOp L W} {addr : L → Place} {s t : Store L W}
    (ok : Present before s) (step : MemStep addr op s t) :
    Present (transfer addr before op) t := by
  cases step with
  | idle | read => exact ok
  | move =>
    intro l h
    rcases h with ⟨hl, notMoved⟩
    simp [notMoved, ok l hl]
  | replace | assign =>
    intro l hl
    simp only [transfer] at hl
    dsimp only
    split
    · exact ⟨_, rfl⟩
    · rename_i miss
      exact ok l (hl.resolve_right miss)

/-- Static transfer facts at a graph edge. At a join, the successor's must
information is contained in the transfer result of *every* predecessor. -/
structure Graph (N L W : Type) where
  instr : N → MemOp L W
  edge : N → N → Prop
  must : N → L → Prop
  addr : L → Place

structure Verified (g : Graph N L W) : Prop where
  access : ∀ n l, needs g.addr (g.instr n) l → g.must n l
  join : ∀ n m, g.edge n m → ∀ l, g.must m l → transfer g.addr (g.must n) (g.instr n) l

inductive Reach (g : Graph N L W) (entry : N) (initial : Store L W) : N → Store L W → Prop where
  | start : Reach g entry initial entry initial
  | next : Reach g entry initial n s → g.edge n m → MemStep g.addr (g.instr n) s t →
      Reach g entry initial m t

/-- All reached stores include the definite leaves. Any reached instruction
can execute. This includes finite prefixes of paths with an arbitrary number of joins. -/
theorem graph_prefix_safety {g : Graph N L W} (valid : Verified g)
    (start : Present (g.must entry) initial) (trace : Reach g entry initial n s) :
    Present (g.must n) s ∧ ∃ t, MemStep g.addr (g.instr n) s t := by
  have safe : Present (g.must n) s := by
    induction trace with
    | start => exact start
    | next _ edge step ih =>
      exact fun l known => memory_preservation ih step l (valid.join _ _ edge l known)
  exact ⟨safe, memory_progress safe (valid.access n)⟩

/-- Use/def liveness of protecting identities, including all pins at dispatch. -/
structure Loans (N : Type) where
  edge : N → N → Prop
  uses : N → Nat → Prop
  defines : N → Nat → Prop
  live : N → Nat → Prop
  equation : ∀ n g, live n g ↔ uses n g ∨ ((∃ m, edge n m ∧ live m g) ∧ ¬defines n g)

inductive NoIssue (cfg : Loans N) (g : Nat) : N → N → Prop where
  | here : NoIssue cfg g n n
  | step : cfg.edge n m → ¬cfg.defines n g → NoIssue cfg g m endpoint → NoIssue cfg g n endpoint

/-- An already-prepared actual stays live throughout later actual evaluation
up to dispatch, even when the callee ignores that argument. -/
theorem dispatch_pin_live {cfg : Loans N} (path : NoIssue cfg g n dispatch)
    (pin : cfg.uses dispatch g) : cfg.live n g := by
  induction path with
  | here => exact (cfg.equation _ _).2 (Or.inl pin)
  | step edge notDef _ ih => exact (cfg.equation _ _).2 (.inr ⟨⟨_, edge, ih pin⟩, notDef⟩)

structure Authority where
  footprint : Place
  target : Place
  unique : Bool
  within : Within target footprint

/-- On a live non-authorizing handle, static permission entails permission for
the actual projected addresses. Exclusive writes and unique loans both conflict. -/
theorem projected_permission {loan : Authority} {access target : Place} {exclusive : Bool}
    (inside : Within target access)
    (permitted : Overlap access loan.footprint → exclusive = false ∧ loan.unique = false)
    (dynamicOverlap : Overlap target loan.target) : exclusive = false ∧ loan.unique = false :=
  permitted (footprint_overlap inside loan.within dynamicOverlap)

#print axioms footprint_overlap
#print axioms graph_prefix_safety
#print axioms dispatch_pin_live
#print axioms projected_permission

end Risp.Flow

namespace Risp.Flow

/-- Input to the executable pass is a resolved event graph with finite
instruction and ground-leaf tables. Every successor refers to an existing node. -/
structure Resolved (nodes leaves : Nat) (W : Type) where
  op : Fin nodes → MemOp (Fin leaves) W
  succ : Fin nodes → List (Fin nodes)
  addr : Fin leaves → Place
  entry : Fin nodes
  initialized : Fin leaves → Bool

abbrev Facts (nodes leaves : Nat) := Fin nodes → Fin leaves → Bool

def needsB (addr : L → Place) : MemOp L W → L → Bool
  | .read p, l | .move p, l | .replace p _, l => covers addr p l
  | .idle, _ | .assignRoot .., _ => false

def transferB (addr : L → Place) (before : L → Bool) : MemOp L W → L → Bool
  | .idle, l | .read _, l => before l
  | .move p, l => before l && !covers addr p l
  | .replace p _, l => before l || covers addr p l
  | .assignRoot root _, l => before l || (addr l).root == root

private theorem needs_reflect (addr : L → Place) (op : MemOp L W) (l : L) :
    needsB addr op l = true ↔ needs addr op l := by
  cases op <;> simp [needsB, needs]

private theorem transfer_reflect (addr : L → Place) (before : L → Bool) (op : MemOp L W) (l : L) :
    transferB addr before op l = true ↔ transfer addr (fun k => before k = true) op l := by
  cases op <;> simp [transferB, transfer]

def Resolved.graph (p : Resolved n l W) (known : Facts n l) : Graph (Fin n) (Fin l) W :=
  ⟨p.op, fun i j => j ∈ p.succ i, fun i k => known i k = true, p.addr⟩

/-- Materialize each new matrix before computing the next meet. At entry the
host precondition contributes an additional predecessor. Acyclic paths have
at most 'n' nodes. A final local check also makes cyclic inputs safe to verify. -/
def Resolved.infer (p : Resolved n l W) : Facts n l := Id.run do
  let mut table : Vector (Vector Bool l) n := Vector.replicate n (Vector.replicate l true)
  for _ in [:n+1] do
    let prev := table
    table := Vector.ofFn fun dst => Vector.ofFn fun leaf =>
      (dst != p.entry || p.initialized leaf) &&
      decide (∀ src, dst ∈ p.succ src →
        transferB p.addr (fun k => prev[src][k]) (p.op src) leaf = true)
  return fun i k => table[i][k]

def Resolved.validate (p : Resolved n l W) (known : Facts n l) : Bool :=
  decide (∀ k, known p.entry k = true → p.initialized k = true) &&
  decide (∀ i k, needsB p.addr (p.op i) k = true → known i k = true) &&
  decide (∀ i j, j ∈ p.succ i → ∀ k, known j k = true →
    transferB p.addr (known i) (p.op i) k = true)

def Resolved.check (p : Resolved n l W) : Option (Facts n l) :=
  let known := p.infer
  if p.validate known then some known else none

theorem checked_graph_safe {p : Resolved n l W} (checked : p.check = some known)
    (init : Present (fun k => p.initialized k = true) initial)
    (path : Reach (p.graph known) p.entry initial node s) :
    Present ((p.graph known).must node) s ∧ ∃ t, MemStep p.addr (p.op node) s t := by
  simp only [Resolved.check] at checked
  split at checked
  · rename_i valid
    cases checked
    simp [Resolved.validate, Bool.and_eq_true] at valid
    obtain ⟨⟨entry, readOK⟩, edges⟩ := valid
    apply graph_prefix_safety _ _ path
    · constructor
      · intro i k need
        exact readOK i k ((needs_reflect ..).2 need)
      · intro i j edge k knew
        exact (transfer_reflect ..).1 (edges i j edge k knew)
    · exact fun k h => init k (entry k h)
  · contradiction

/-- Expanding each abstract leaf to its disjoint ground leaves is inverse
image under their origin. This operation preserves both branch intersection
and the removal of a moved field after generic instantiation. -/
def expand (origin : Ground → Abstract) (known : Abstract → Prop) (g : Ground) := known (origin g)

theorem expand_join (origin : G → A) (a b : A → Prop) :
    expand origin (fun k => a k ∧ b k) = fun g => expand origin a g ∧ expand origin b g := rfl

theorem expand_move (origin : G → A) (a part : A → Prop) :
    expand origin (fun k => a k ∧ ¬part k) = fun g => expand origin a g ∧ ¬expand origin part g := rfl

#print axioms checked_graph_safe

end Risp.Flow

namespace Risp.Flow

-- Branch fixture: one arm moves the left field. The join always has the right
-- field. Replacing the partially missing pair fails; whole-root assignment repairs it.
private def branchExample (atJoin : MemOp (Fin 2) UInt32) (readField : Bool) : Resolved 5 2 UInt32 :=
  let root : Place := ⟨0,[]⟩
  let field := fun (b : Bool) => {root with fields := [b]}
  { op := fun i => match i.val with
      | 1 => .move (field false)
      | 3 => atJoin
      | 4 => .read (field readField)
      | _ => .idle
    succ := fun i => match i.val with
      | 0 => [1,2]
      | 1 | 2 => [3]
      | 3 => [4]
      | _ => []
    addr := fun i => field (i.val == 1)
    entry := 0
    initialized := fun _ => true }

#guard (branchExample .idle true).check.isSome
#guard (branchExample .idle false).check.isNone
#guard (branchExample (.replace ⟨0,[]⟩ (fun _ => 0)) false).check.isNone
#guard (branchExample (.assignRoot 0 (fun _ => 0)) false).check.isSome

end Risp.Flow
