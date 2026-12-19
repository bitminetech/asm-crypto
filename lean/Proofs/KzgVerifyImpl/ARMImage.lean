import Models.KzgVerifyImplImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 28000000

namespace Crypto.Kzg.VerifyImpl.ARM64

open Crypto.KzgVerifyImpl.Image
open Crypto.Poly1305 (linkedLayout)

def calls : List (Nat × Int) :=
  [(52, arm64NegDelta),
   (64, arm64CanonicalDelta),
   (176, arm64G1MulDelta),
   (192, arm64G1AddDelta),
   (364, arm64Fp2NegDelta),
   (456, arm64NegDelta),
   (468, arm64CanonicalDelta),
   (644, arm64G2MulDelta),
   (660, arm64G2AddDelta),
   (684, arm64PairingDelta)]

theorem exact_calls : calls.map Prod.fst = arm64Calls := by decide +kernel

theorem layout :
    linkedLayout Crypto.Keccak256.ARM64.decodeChunk (fun _ => 4) Crypto.Poly1305.ARM64.flow
      0 arm64Instructions calls 712 = true := by decide +kernel

#print axioms exact_calls
#print axioms layout

end Crypto.Kzg.VerifyImpl.ARM64
