import Proofs.KzgVerifyCellKzgProofBatch.LinearWrites
import Proofs.KzgVerifyBlobKzgProofBatch.LinearTransfer

set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 2000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.Linear
open Crypto.Baseline (BorrowScope)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open VerifyBlobKzgProofBatch.Weights (point_view)
open BatchInverse (residue)
open EthLib.Cryptography.Kzg (KZGCommitment KZGProof CosetEvals)

variable {k : Linear} {l : Layout} {v : Input} {a : Values} {z : Header} {m t : Arm64.Memory}
    {cs : Array KZGCommitment} {es : Array CosetEvals} {ps : Array KZGProof}

theorem Filled.restrict (scope : BorrowScope) (h : Filled k l v a z m) :
    Filled k l v a z (restrictMem scope m) := by
  refine ⟨by rw [restricted_read64];exact h.count,by rw [restricted_read64];exact h.size,
    fun j lt => (h.data.point j lt).move (point_view scope _ _),?_⟩
  intro j lt
  simpa only [Fft.cells,residue,readLimbs,restricted_read64] using h.data.scalar j lt

theorem Filled.same (one : Filled k l v a z m) (two : Filled k l v a z t)
    (ok : Values.Valid v cs es ps a) :
    (z.request k l v a.points.size).xs m = (z.request k l v a.points.size).xs t := by
  apply Vector.toArray_inj.mp
  exact (one.arrays ok).2.trans (two.arrays ok).2.symm

#print axioms Filled.restrict
#print axioms Filled.same
end Crypto.Kzg.VerifyCellKzgProofBatch.Linear
