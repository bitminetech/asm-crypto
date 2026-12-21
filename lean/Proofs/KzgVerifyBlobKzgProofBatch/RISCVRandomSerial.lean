import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRandomStage
import Proofs.KzgVerifyBlobKzgProof.RISCVHashLift
set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.NativeHash
open Crypto.Baseline (BorrowScope Authority Address)
open Crypto.Kzg.Challenge.RISCV64 (Code)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)
open Crypto.Kzg.FrFromDigest.RISCV64 (Image)
open Crypto.BlsFp6Mul.RISCV64 (view)

theorem reduced {base : Addr} {s t : CPU} {g : Reduction.Grant base s} {e}
    (run : Reduction.Run g e t) : Walk s e t := by
  obtain ⟨_,_,_,_,_,steps,rfl⟩ := run
  have text (i : Image) : TextImage i.bytes (i.address base) s := by
    have small : TextImage i.bytes (i.address base) g.callee.cpu :=
      ⟨g.callee.image i,g.callee.executable i⟩
    rw [g.original] at small
    exact small.widen
  have head := Walk.poly (text .canonical) (Code.verified .linuxProbe .digest) steps.wrapper
  have mul := head.append (.poly ((text .multiply).advance head.stable)
    (Code.verified .linuxProbe .multiply) steps.multiply)
  exact mul.append (.poly ((text .canonical).advance mul.stable)
    (Code.verified .linuxProbe .digest) steps.returnPath)

#print axioms reduced
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.NativeHash
