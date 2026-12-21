import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcOps
import Proofs.KzgChallenge.ARMSha

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Binding
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Dispatch (Placement delta)

def placement : Crypto.Kzg.Challenge.ARM64.Image → Placement
  | .linuxProbe => ("linux-arm64-probe", 19696, #[174, 18, 0, 148])
  | .linux => ("linux-arm64-runner", -87648, #[218, 169, 255, 151])
  | .linuxShaProbe => ("linux-arm64-sha-probe", 19696, #[174, 18, 0, 148])
  | .linuxSha => ("linux-arm64-sha-runner", -87712, #[202, 169, 255, 151])
  | .windowsProbe => ("windows-arm64-probe", 19696, #[174, 18, 0, 148])
  | .windows => ("windows-arm64-runner", 46288, #[166, 44, 0, 148])
  | .windowsShaProbe => ("windows-arm64-sha-probe", 19696, #[174, 18, 0, 148])
  | .windowsSha => ("windows-arm64-sha-runner", 46288, #[166, 44, 0, 148])
  | .macos => ("macos-arm64-probe", -51952, #[182, 204, 255, 151])
  | .macosSha => ("macos-arm64-sha-probe", -52016, #[166, 204, 255, 151])

theorem installed (img : Crypto.Kzg.Challenge.ARM64.Image) :
    placement img ∈ arm64ShaCalls := by
  cases img <;> decide +kernel

theorem sharedSHA (img : Crypto.Kzg.Challenge.ARM64.Image) :
    delta (placement img) (Calculate.call false) + img.linked.shaOffset =
      (placement img).2.1 := by
  cases img <;> decide +kernel

#print axioms installed
#print axioms sharedSHA
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Binding
