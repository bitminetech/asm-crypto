import Models.BlsMillerAddImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000

namespace Crypto.BlsMillerAdd.ARM64

open Crypto.BlsMillerAdd.Image
open Crypto.Poly1305 (linkedLayout)

def calls : List (Nat × Int) :=
  [ (60, arm64SquareDelta), (76, arm64MulDelta), (92, arm64MulDelta),
    (108, arm64SubDelta), (124, arm64MulDelta), (140, arm64SubDelta),
    (156, arm64MulDelta), (172, arm64MulDelta), (188, arm64MulDelta),
    (204, arm64SubDelta), (220, arm64ScaleDelta), (232, arm64NegDelta),
    (248, arm64ScaleDelta), (372, arm64G2AddDelta) ]

theorem exact_calls : calls.map Prod.fst = arm64Calls := by decide +kernel

theorem layout :
    linkedLayout Crypto.Keccak256.ARM64.decodeChunk (fun _ => 4) Crypto.Poly1305.ARM64.flow
      0 arm64Instructions calls 408 = true := by
  decide +kernel

#print axioms exact_calls
#print axioms layout

end Crypto.BlsMillerAdd.ARM64
