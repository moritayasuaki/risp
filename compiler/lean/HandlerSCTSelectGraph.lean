import HandlerSCTSelectAttach
import HandlerSCTSelectExpand
import HandlerSCTSelectForest
import HandlerSCTSelectEmit

/-!
The graph producer and the single-root lower bound. The fixed-width
program is built from stack transductions. Proofs of membership, reducedness
and width constrain the inputs on which we prove its running time and result.
The machine receives just the SAT bit string.
-/
namespace Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector
open SingleSAT SingleTime SelectTag SelectFlag SelectBits

namespace Machine
variable {I : Type} {x : I → Bits} {f : I → CNF} {k : Nat}
  {ds : I → List BDD} {xs : I → List Var}

private theorem attach_red {ds : List BDD} {xs : List Var} (s : Bank)
    (h : Live ds xs) (z : Var) (p : List Var) (a : Env) : Reduced (s.attach ds z p a) :=
  (s.attach_small h z p a).1

theorem Build.expandBank {pre : I → List Var} {bank : I → Bank} {z : I → Var}
    (p : Build x pre) (cap : Small x (fun i => 2^(pre i).length))
    {τ σ ys : I → List Var} (live : ∀ i, Live (ds i) (xs i))
    (loaded : ∀ i, (bank i).Loaded (ds i) (xs i) (z i) (τ i) (σ i))
    (hd : ∀ i, z i ∈ pre i) (incl : ∀ i, (bank i).sel ⊆ pre i)
    (perm : ∀ i, (pre i ++ ys i).Perm (bank i).tests)
    (sorted : ∀ i, (pre i ++ ys i).Pairwise Before)
    (t : Mapper x (fun i => Bellman.keys (pre i))
      (fun i w => (bank i).attach (ds i) (z i) (pre i) (fun v => w.contains v))) :
    Build x (fun i => (bank i).root (ds i) (z i) (pre i)) :=
  p.expandTree (terminal := fun i => (bank i).attach (ds i) (z i) (pre i)) cap
    (fun i => (List.pairwise_append.mp (sorted i)).1)
    (fun i => attach_red (bank i) (live i) (z i) (pre i))
    (fun i => Bank.attach_after (loaded i) (live i) (hd i) (incl i) (perm i) (sorted i)) t

/-- Evaluate the selected and restricted forest root for each assignment
to the logarithmic prefix. Collapse the table from the last test to the
first, reducing at each step. -/
theorem Build.bankRoot (a : ∀ i, Bank.Storage (ds i) (xs i))
    (forest : Build x ds) (vs : Build x (fun i => (a i).τ))
    (n : Build x (fun i => count (ds i) + (ds i).length))
    (pre : Build x (fun i => (a i).pre)) (z : Build x (fun i => (a i).z))
    (cap : Small x (fun i => 2^(a i).pre.length)) :
    Build x (fun i => (a i).query.root) := by
  change Build x (fun i => Bank.root (a i).bank (ds i) (a i).z (a i).pre)
  let keys := fun i => Bellman.keys (a i).pre
  refine pre.expandBank (bank := fun i => (a i).bank) (z := fun i => (a i).z)
    cap (fun i => (a i).live) (fun i => (a i).ready.2.1) (fun i => (a i).hd) ?_
    (fun i => (a i).order_perm) (fun i => (a i).sorted) ?_
  · intro i
    rw [(a i).ready.2.1.sel]
    exact List.Subset.trans (a i).ready.1.subset (a i).incl
  exact Build.attach (fun j : Member keys => a j.val.1)
    (forest.outer keys) (vs.outer keys) (n.outer keys) (pre.outer keys)
    (z.outer keys) (mapperEl x keys)


/-- Both the original tags and the new pins have logarithmic length.
Their combination still admits polynomial enumeration. -/
theorem Small.header (h : ∀ i, Width (f i) k)
    (d : Small x (fun i => demand (f i) k))
    (n : Small x (fun i => count (tagged (h i)).ds + (tagged (h i)).ds.length)) :
    Small x (fun i => 2^(store (h i)).pre.length) := by
  apply (((Small.const x 2).mul ((Small.const x 2).mul d)).mul n.selectRadius).mono
  intro i
  have pos : demand (f i) k ≠ 0 := by unfold demand; omega
  rw [store_len,Nat.pow_add,Nat.pow_add,Nat.pow_one,Nat.pow_succ]
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_left
  rw [Nat.mul_comm 2]
  exact Nat.mul_le_mul_right _ (Nat.log2_self_le pos)

theorem Build.graph (a : Build x f) (h : ∀ i, Width (f i) k) :
    Can x (fun i => SelectBits.query (store (h i)).query) := by
  let b := fun i => store (h i)
  have forest := a.tagged_ds h
  have n := (forest.countNodes (fun i => (b i).live.red)).add forest.length
  have d := a.demand h
  have vs : Build x (fun i => (b i).τ) :=
    (d.log2.add (Build.const x 1)).pins ((Build.const x 8192).mul n.selectRadius)
  have z : Build x (fun i => (b i).z) := Build.const x enable
  have pre : Build x (fun i => (b i).pre) := z.cons ((a.tagTests h).append vs)
  have cap := Small.header (x := x) h (by simpa only [bits_nat] using d.size)
    (by simpa only [bits_nat] using n.size)
  exact Build.query (q := fun i => (b i).query) (Build.bankRoot b forest vs n pre z cap)
    (pre.append a.dataTests) (Build.const x 0)

end Machine


/-- One finite stack program and one polynomial per clause width.
All intermediate work, including reading the input, selector optimization,
tree construction and serialization, is charged by `Run`. -/
theorem graphTime : GraphTime := by
  intro k
  let Inputs := {f : CNF // Width f k}
  let marked (i : Inputs) := boost i.val.eraseDups
  have width (i : Inputs) : Width (marked i) (k+2) :=
    boost_width (SingleCompose.width i.property)
  obtain ⟨machine,p,run⟩ := (Machine.parse_sat marked).graph width
  refine ⟨machine,p,fun f h => ?_⟩
  obtain ⟨t,exec,le⟩ := run ⟨f,h⟩
  exact ⟨t,by rw [graphBits_eq h]; exact exec,
    Nat.le_trans le (p.mono (Nat.le_add_left _ _))⟩

theorem encoderTime : EncoderTime := encode_time graphTime

/-- For each fixed saving in the exponent, some polynomial node promise
already precludes an optimizer at that rate under deterministic SETH. -/
theorem compact_order (hard : SETH sat) (d : Nat) (hd : d ≥ 2) :
    ∃ degree, ¬FastOrderRate query SelectFlag.order degree d :=
  compact_order_of_graphTime hard graphTime d hd

#print axioms graphTime
#print axioms encoderTime
#print axioms compact_order
end Risp.HandlerGroup.SizeChange.ROBDD.Exact.Selector
