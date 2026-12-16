import Models.BlsClearCofactorImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 7000000

namespace Crypto.BlsClearCofactor.ARM64
open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256.ARM64 (decodeChunk)
open Crypto.BlsClearCofactorImage

theorem layout :
    linkedLayout decodeChunk (fun _ => 4) Crypto.P256.PointMul.ARM64.flow
      0 arm64Instructions [(52, arm64SignedDelta), (64, arm64PsiDelta), (76, arm64DoubleDelta), (84, arm64Psi2Delta), (96, arm64NegDelta), (112, arm64AddDelta), (128, arm64AddDelta), (144, arm64SignedDelta), (160, arm64AddDelta), (176, arm64AddDelta), (188, arm64NegDelta), (204, arm64AddDelta)] 236 = true := by
  decide +kernel
end Crypto.BlsClearCofactor.ARM64
