import Models.BlsPairingCheckImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 28000000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.BlsPairingCheck.Image
open Crypto.Poly1305 (linkedLayout)

def calls : List (Nat × Int) :=
  [(388, arm64G2AffineDelta),
   (400, arm64G1AffineDelta),
   (448, arm64MillerDelta),
   (460, arm64ConjugateDelta),
   (476, arm64MultiplyDelta),
   (536, arm64FinalDelta)]

theorem exact_calls : calls.map Prod.fst = arm64Calls := by decide +kernel

theorem layout :
    linkedLayout Crypto.Keccak256.ARM64.decodeChunk (fun _ => 4) Crypto.Poly1305.ARM64.flow
      0 arm64Instructions calls 1080 = true := by decide +kernel

#print axioms exact_calls
#print axioms layout

end Crypto.BlsPairingCheck.ARM64
