import Models.BlsG2MulProfileImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG2Mul.ARM64
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.BlsG2MulProfileImage

theorem layout :
    linkedLayout decodeChunk (fun _ => 4) Crypto.P256.PointMul.ARM64.flow
      0 arm64Instructions [(184, arm64DoubleDelta), (384, arm64AddDelta),
        (536, arm64AddDelta)] 572 = true := by
  decide +kernel

#print axioms layout
end Crypto.BlsG2Mul.ARM64
