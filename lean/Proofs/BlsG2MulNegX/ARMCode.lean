import Models.BlsG2MulNegXImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

namespace Crypto.BlsG2MulNegX.ARM64
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.BlsG2MulNegXImage

theorem layout :
    linkedLayout decodeChunk (fun _ => 4) Crypto.P256.PointMul.ARM64.flow
      0 arm64Instructions [(44, arm64MulDelta), (56, arm64NegDelta)] 84 = true := by
  decide +kernel
end Crypto.BlsG2MulNegX.ARM64
