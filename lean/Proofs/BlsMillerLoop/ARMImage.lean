import Models.BlsMillerLoopImage
import Proofs.P256PointMul.Code

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 24000000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.BlsMillerLoop.Image
open Crypto.Poly1305 (linkedLayout)

def flow (site : Nat) (op : Arm64.Instr) : Option Crypto.HMACSHA256.Flow :=
  match op with
  | .tbz _ _ _ _ disp => some (.branch ((site : Int) + disp.toInt))
  | .dataProc2 .W64 .LSRV .. => some .next
  | _ => Crypto.Poly1305.ARM64.flow site op

def calls : List (Nat × Int) :=
  [(420, arm64SquareDelta),
   (468, arm64DoubleDelta),
   (484, arm64MulLineDelta),
   (560, arm64AddDelta),
   (576, arm64MulLineDelta)]

theorem exact_calls : calls.map Prod.fst = arm64Calls := by decide +kernel

theorem layout :
    linkedLayout Crypto.Keccak256.ARM64.decodeChunk (fun _ => 4) flow
      0 arm64Instructions calls 652 = true := by decide +kernel

#print axioms exact_calls
#print axioms layout

end Crypto.BlsMillerLoop.ARM64
