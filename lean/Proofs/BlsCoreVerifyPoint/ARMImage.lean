import Models.BlsCoreVerifyPointImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 28000000

namespace Crypto.BlsCoreVerifyPoint.ARM64

open Crypto.BlsCoreVerifyPoint.Image
open Crypto.Poly1305 (linkedLayout)

def calls : List (Nat × Int) :=
  [(64, arm64UncompressDelta),
   (80, arm64SubgroupDelta),
   (180, arm64NegDelta),
   (200, arm64HashDelta),
   (324, arm64PairingDelta)]

theorem exact_calls : calls.map Prod.fst = arm64Calls := by decide +kernel

theorem layout :
    linkedLayout Crypto.Keccak256.ARM64.decodeChunk (fun _ => 4) Crypto.Poly1305.ARM64.flow
      0 arm64Instructions calls 356 = true := by decide +kernel

#print axioms exact_calls
#print axioms layout

end Crypto.BlsCoreVerifyPoint.ARM64
