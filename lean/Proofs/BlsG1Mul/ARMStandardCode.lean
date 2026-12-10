import Models.BlsG1MulStandardImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.BlsG1MulStandardImage

theorem layout :
    linkedLayout decodeChunk (fun _ => 4) Crypto.P256.PointMul.ARM64.flow
      0 arm64Instructions [(144, arm64DoubleDelta), (304, arm64AddDelta),
        (416, arm64AddDelta)] 452 = true := by
  decide +kernel

#print axioms layout
end Crypto.BlsG1Mul.ARM64.Standard
