import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVCompare
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVPointSetup
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Region)
variable {b : Buffers} {q : Request} {p : Phase} {k : Nat}
variable {s u w : CPU}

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
  cases phase <;> first | exact setup.saved9 | exact False.elim (ne rfl)

theorem Compared.commit_args {i : Fin q.m} (a : Compared s u b q .commit i.val) :
    let w := run commitArgs u
    PointSetup u w b b.commitments i.val 32 (b.insert q.m i.val u.mem) ∧
    Working w b q (i.val+1) ∧ cursor w .commit = BitVec.ofNat 64 i.val := by
  have d := a.head.data
  have setup := commitArgs_effect u b q i.val
    d.commitments d.dest a.head.position
  obtain ⟨raw,head⟩ := d.ready.inserted d.payload (show b.Built q _ i.val from d.table) i.isLt
  obtain ⟨data,cur⟩ := d.point (next := i.val+1) setup raw head
  exact ⟨setup,data,(cur .commit (by decide)).trans a.head.position⟩

theorem Compared.proof_args {i : Fin q.n} (a : Compared s u b q .proof i.val) :
    let w := run proofArgs u
    PointSetup u w b b.proofs i.val 14 u.mem ∧
    Working w b q q.m ∧ cursor w .proof = BitVec.ofNat 64 i.val := by
  have d := a.head.data
  have setup := proofArgs_effect u b i.val
    d.proofs d.dest a.head.position
  obtain ⟨data,cur⟩ := d.point (next := q.m) setup d.payload d.table
  exact ⟨setup,data,(cur .proof (by decide)).trans a.head.position⟩

#print axioms Compared.commit_args
#print axioms Compared.proof_args
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
