import Proofs.KzgVerifyBlobKzgProofBatch.X86CalcOps
import Proofs.KzgChallenge.X86Invocation

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 12000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Binding
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Dispatch (Placement delta)

def placement : Crypto.Kzg.Challenge.X86_64.Image → Placement
  | .linuxProbe => ("linux-x86_64-probe", 20320, #[232, 177, 76, 0, 0])
  | .linuxRunner => ("linux-x86_64-runner", -110992, #[232, 193, 75, 254, 255])
  | .windowsProbe => ("windows-x86_64-probe", 20320, #[232, 177, 76, 0, 0])
  | .windowsRunner => ("windows-x86_64-runner", 53024, #[232, 113, 204, 0, 0])
  | .macosProbe => ("macos-x86_64-probe", -66848, #[232, 49, 248, 254, 255])
  | .linuxShaProbe => ("linux-x86_64-sha-probe", 20208, #[232, 65, 76, 0, 0])
  | .linuxShaRunner => ("linux-x86_64-sha-runner", -110976, #[232, 209, 75, 254, 255])
  | .windowsShaProbe => ("windows-x86_64-sha-probe", 20208, #[232, 65, 76, 0, 0])
  | .windowsShaRunner => ("windows-x86_64-sha-runner", 52912, #[232, 1, 204, 0, 0])
  | .macosShaProbe => ("macos-x86_64-sha-probe", -66832, #[232, 65, 248, 254, 255])

theorem installed (img : Crypto.Kzg.Challenge.X86_64.Image) :
    placement img ∈ (Calls.profiles img.accelerated) := by
  cases img <;> decide +kernel

theorem sharedSHA (img : Crypto.Kzg.Challenge.X86_64.Image) :
    delta (placement img) (Calculate.call false) + img.linked.shaOffset =
      (placement img).2.1 := by
  cases img <;> decide +kernel

#print axioms installed
#print axioms sharedSHA
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Binding
