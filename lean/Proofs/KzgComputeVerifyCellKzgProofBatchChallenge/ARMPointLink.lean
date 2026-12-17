import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMCompare
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMPointSetup
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Region)
variable {b : Buffers} {q : Request} {p : Phase} {k : Nat}
variable {s u w : State}

theorem Working.point {item : ListBuffer} {i len next : Nat} {m : Arm64.Memory}
    (a : Working s b q k) (setup : PointSetup s u b item i len m)
    (raw : b.Payload q m) (built : b.Built q m next) :
    Working u b q next ∧ (∀ phase : Phase, phase ≠ .index → cursor u phase = cursor s phase) := by
  rw [← setup.written] at raw built
  refine ⟨⟨a.ready,raw,built,
    setup.saved0.trans a.commitments,
    setup.saved1.trans a.commitmentIndices,
    setup.saved2.trans a.cellIndices,
    setup.saved3.trans a.cells,
    setup.saved4.trans a.proofs,
    setup.saved5.trans a.dest,
    setup.saved6.trans a.result,
    setup.saved7.trans a.m,
    setup.saved8.trans a.n⟩,?_⟩
  intro phase ne
  exact setup.saved9

theorem Compared.commit_args {i : Fin q.m} (a : Compared s u b q .commit i.val)
    (write : ∀ p, b.scratch.Contains p → u.mem.canWrite p 1 = true) :
    let w := runDecoded commitArgs u
    PointSetup u w b b.commitments i.val 20 (b.insert q.m i.val u.mem) ∧
    Working w b q (i.val+1) ∧ cursor w .commit = BitVec.ofNat 64 i.val := by
  have d := a.head.data
  have setup := commitArgs_effect u b q i.val (d.ready.slot_writable i _ write)
    d.commitments d.dest a.head.position
  obtain ⟨raw,head⟩ := d.ready.inserted d.payload (show b.Built q _ i.val from d.table) i.isLt
  obtain ⟨data,cur⟩ := d.point (next := i.val+1) setup raw head
  exact ⟨setup,data,(cur .commit (by decide)).trans a.head.position⟩

theorem Compared.proof_args {i : Fin q.n} (a : Compared s u b q .proof i.val) :
    let w := runDecoded proofArgs u
    PointSetup u w b b.proofs i.val 12 u.mem ∧
    Working w b q q.m ∧ cursor w .proof = BitVec.ofNat 64 i.val := by
  have d := a.head.data
  have setup := proofArgs_effect u b i.val
    d.proofs d.dest a.head.position
  obtain ⟨data,cur⟩ := d.point (next := q.m) setup d.payload d.table
  exact ⟨setup,data,(cur .proof (by decide)).trans a.head.position⟩

#print axioms Compared.commit_args
#print axioms Compared.proof_args
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
