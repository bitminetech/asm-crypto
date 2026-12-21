import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCalcOps
import Proofs.KzgChallenge.RISCVCode

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Binding
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Dispatch (Placement delta)

def placement : Crypto.Kzg.Challenge.RISCV64.Image → Placement
  | .linuxProbe => ("linux-riscv64-probe", 17936, #[239, 64, 160, 60])
  | .linuxRunner => ("linux-riscv64-runner", -89424, #[239, 160, 174, 134])

theorem installed (img : Crypto.Kzg.Challenge.RISCV64.Image) :
    placement img ∈ riscvShaCalls := by
  cases img <;> decide +kernel

theorem sharedSHA (img : Crypto.Kzg.Challenge.RISCV64.Image) :
    delta (placement img) (Calculate.call false) + img.linked.shaOffset =
      (placement img).2.1 := by
  cases img <;> decide +kernel

#print axioms installed
#print axioms sharedSHA
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Binding
