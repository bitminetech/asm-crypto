import Proofs.Secp256k1Verify.ARMFinish
import Proofs.Secp256k1Verify.ARMCalls

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Arm64
open Crypto.Secp256k1.PointDouble.ARM64 (move)
open Crypto.Poly1305.ARM64 (addImm routineImage checkStraightLine)

def pointers : List Instr :=
  [move .x19 .x0,move .x20 .x1,move .x21 .x2,move .x22 .x3,
   .adr false .x26 4744,addImm .x1 .sp 0,move .x0 .x19]

set_option maxRecDepth 92000
set_option maxHeartbeats 40000000

theorem pointer_bytes : span 8 7 = pointers := by decide +kernel

theorem pointers_checked :
    checkStraightLine (routineImage VerifyImage.ARM64.instructions) 32 pointers = true := by
  decide +kernel

end Crypto.Secp256k1.Verify.ARM64
