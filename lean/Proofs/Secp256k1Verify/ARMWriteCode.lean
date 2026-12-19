import Proofs.Secp256k1Verify.ARMRestore

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Arm64
open Crypto.Poly1305.ARM64 (callerEnter routineImage checkStraightLine)

def publish : List Instr :=
  [.str .X64 .x23 (.Offset .x22 0), .moveWide .W64 .MOVZ .x0 0 0]

def saveCode := callerEnter 832

set_option maxRecDepth 95000
set_option maxHeartbeats 120000000

theorem publish_bytes : span 190 2 = publish := by decide +kernel
theorem save_bytes : span 0 8 = saveCode := by decide +kernel

theorem opening_checked : checkStraightLine (routineImage VerifyImage.ARM64.instructions) 0 saveCode = true := by
  decide +kernel

theorem publish_checked : checkStraightLine (routineImage VerifyImage.ARM64.instructions) 760 publish = true := by
  decide +kernel

theorem closing_checked : checkStraightLine (routineImage VerifyImage.ARM64.instructions) 768 closing = true := by
  decide +kernel

end Crypto.Secp256k1.Verify.ARM64
