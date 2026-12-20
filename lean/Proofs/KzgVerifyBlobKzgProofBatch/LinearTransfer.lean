import Proofs.BlsFp6Mul.RISCVMemoryView
import Proofs.KzgVerifyBlobKzgProofBatch.LinearFrame

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.Weights

open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages.Workspace (slot Ready Usable)
open Crypto.Kzg.BatchInverse (residue scalar_same)
open Crypto.Kzg.FrInverse (encode encodeValue)
open Crypto.Kzg.FrSub (ScalarBytes)
open Transcript (randomSlot randomValue Randomized Writes)
open EthLib.Base.ByteOrder (toLE)
open EthLib.Cryptography.Bls (Fr)
open EthLib.Cryptography.Kzg (computePowers size_computePowers)

open Crypto.Baseline (BorrowScope)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_read64)
open Crypto.P256.ModAdd.ARM64 (readLimbs)

variable {l : Linear} {r : Region} {n : Nat} {m t : Arm64.Memory} {a : Batch}

theorem point_view (scope : BorrowScope) (m : Arm64.Memory) (p : Address) :
    Crypto.BlsG1Double.readPoint (restrictMem scope m) p = Crypto.BlsG1Double.readPoint m p := by
  simp only [Crypto.BlsG1Double.readPoint,Crypto.BlsFpNeg.ARM64.readWords,restricted_read64]

theorem Inputs.restrict (scope : BorrowScope) (h : Inputs l r n m a) :
    Inputs l r n (restrictMem scope m) a := by
  refine ⟨by rw [restricted_read64];exact h.count,by rw [restricted_read64];exact h.size,
    h.plen,h.xlen,fun j lt => (h.point j lt).move (point_view scope _ _),?_⟩
  intro j lt
  simpa only [Fft.cells,residue,readLimbs,restricted_read64] using h.scalar j lt

theorem Output.restore {scope : BorrowScope} (h : Output l r (restrictMem scope m) a) :
    Output l r m a :=
  G1Fft.HasPoint.move h (point_view scope _ _).symm

#print axioms point_view
#print axioms Inputs.restrict
#print axioms Output.restore

end Crypto.Kzg.VerifyBlobKzgProofBatch.Weights
