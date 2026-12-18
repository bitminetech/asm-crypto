import Models.BlsMillerDoubleImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 20000000

namespace Crypto.BlsMillerDouble.ARM64

open Crypto.BlsMillerDouble.Image
open Crypto.Poly1305 (linkedLayout)

def calls : List (Nat × Int) :=
  [ (56, arm64SquareDelta), (68, arm64SquareDelta), (80, arm64SquareDelta),
    (96, arm64AddDelta), (112, arm64AddDelta), (128, arm64MulDelta),
    (144, arm64AddDelta), (160, arm64SubDelta), (176, arm64MulDelta),
    (192, arm64ScaleDelta), (204, arm64NegDelta), (220, arm64AddDelta),
    (236, arm64MulDelta), (252, arm64MulDelta), (268, arm64ScaleDelta),
    (368, arm64SquareDelta), (384, arm64AddDelta), (396, arm64SquareDelta),
    (412, arm64SubDelta), (428, arm64SubDelta), (444, arm64AddDelta),
    (456, arm64SquareDelta), (472, arm64AddDelta), (488, arm64SubDelta),
    (504, arm64SubDelta), (520, arm64MulDelta), (536, arm64AddDelta),
    (552, arm64AddDelta), (568, arm64AddDelta), (584, arm64SubDelta) ]

theorem exact_calls : calls.map Prod.fst = arm64Calls := by decide +kernel

theorem layout :
    linkedLayout Crypto.Keccak256.ARM64.decodeChunk (fun _ => 4) Crypto.Poly1305.ARM64.flow
      0 arm64Instructions calls 676 = true := by
  decide +kernel

#print axioms exact_calls
#print axioms layout

end Crypto.BlsMillerDouble.ARM64
