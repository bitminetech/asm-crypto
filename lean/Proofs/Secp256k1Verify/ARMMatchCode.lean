import Proofs.Secp256k1Verify.Match
import Proofs.Secp256k1Verify.ARMCallCode
import Proofs.Secp256k1Sign.ARMResidueReplay

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Sign.ARM64 (fetchWords reduction)
open Arm64
open Crypto.Poly1305.ARM64 (addImm routineImage checkStraightLine)

def compareR : List Instr :=
  [addImm .x15 .sp 544,
   .ldp .W64 false .x13 .x14 (.Offset .x15 0),.ldp .W64 false .x15 .x16 (.Offset .x15 16),
   .logicalShift .W64 .EOR .x9 .x9 .x13 .LSL 0,
   .logicalShift .W64 .EOR .x10 .x10 .x14 .LSL 0,
   .logicalShift .W64 .EOR .x11 .x11 .x15 .LSL 0,
   .logicalShift .W64 .EOR .x12 .x12 .x16 .LSL 0,
   .logicalShift .W64 .ORR .x9 .x9 .x10 .LSL 0,
   .logicalShift .W64 .ORR .x11 .x11 .x12 .LSL 0,
   .logicalShift .W64 .ORR .x9 .x9 .x11 .LSL 0,
   .addSubImm .W64 .SUBS .xzr .x9 0 false,
   .condSelect .W64 .CSINC .x23 .xzr .xzr .NE]

def checkX := (fetchWords 480 ++ reduction) ++ compareR

set_option maxRecDepth 95000
set_option maxHeartbeats 120000000

theorem compare_bytes : span 165 25 = checkX := by decide +kernel

theorem compare_checked : checkStraightLine (routineImage VerifyImage.ARM64.instructions) 660 checkX = true := by
  decide +kernel

end Crypto.Secp256k1.Verify.ARM64
