import Models.BlsCoreVerifyImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 47936
set_option maxHeartbeats 27999936

namespace Crypto.BlsCoreVerify.ARM64

open Crypto.BlsCoreVerify.Image
open Crypto.Poly1305 (linkedLayout)

def calls : List (Nat × Int) :=
  [(64, arm64UncompressDelta),
   (80, arm64SubgroupDelta),
   (100, arm64ValidateDelta),
   (116, arm64NegDelta),
   (136, arm64HashDelta),
   (260, arm64PairingDelta)]

theorem exact_calls : calls.map Prod.fst = arm64Calls := by decide +kernel

theorem layout :
    linkedLayout Crypto.Keccak256.ARM64.decodeChunk (fun _ => 4) Crypto.Poly1305.ARM64.flow
      0 arm64Instructions calls 292 = true := by decide +kernel

#print axioms exact_calls
#print axioms layout

end Crypto.BlsCoreVerify.ARM64
