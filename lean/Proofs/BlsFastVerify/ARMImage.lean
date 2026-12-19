import Models.BlsFastVerifyImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 47936
set_option maxHeartbeats 27999936

namespace Crypto.BlsFastVerify.ARM64

open Crypto.BlsFastVerify.Image
open Crypto.Poly1305 (linkedLayout)

def calls : List (Nat × Int) :=
  [(68, arm64AggregateDelta),
   (84, arm64CompressDelta),
   (108, arm64CoreDelta)]

theorem exact_calls : calls.map Prod.fst = arm64Calls := by decide +kernel

theorem layout :
    linkedLayout Crypto.Keccak256.ARM64.decodeChunk (fun _ => 4) Crypto.Poly1305.ARM64.flow
      0 arm64Instructions calls 140 = true := by decide +kernel

#print axioms exact_calls
#print axioms layout

end Crypto.BlsFastVerify.ARM64
