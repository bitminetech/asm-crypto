import Proofs.P256Verify.ARMInput
import Proofs.P256Sign.ARMGate
import Proofs.P256Sign.ARMStore
import Proofs.P256Sign.ARMReduction

namespace Crypto.P256.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)
open Sign.ARM64 (reduction storeWords combine loadOrder )

open Crypto.Poly1305.ARM64 (routineImage checkStraightLine addImm)
open Crypto.P256.PointLoad.ARM64 (compareModulus)

def resetFlag : List Instr := [.moveWide .W64 .MOVZ .x23 0 0]
def zeroGate (first : Bool) := combine ++ [.cbz .W64 false .x13 (if first then 648 else 564)]
def boundR := (loadOrder ++ compareModulus) ++ [.bCond .CS 620]
def advanceSig := [addImm .x15 .x21 32]
def boundS := (loadOrder ++ compareModulus) ++ [.bCond .CS 536]

set_option maxRecDepth 90000
set_option maxHeartbeats 130000000

theorem resetFlag_bytes : span 17 1 = resetFlag := by decide +kernel

theorem resetFlag_checked :
    checkStraightLine (routineImage VerifyImage.ARM64.instructions) 68 resetFlag = true := by
  decide +kernel

theorem readR_bytes : span 18 6 = loadInput .firstHalf := by decide +kernel

theorem readR_checked :
    checkStraightLine (routineImage VerifyImage.ARM64.instructions) 72 (loadInput .firstHalf) = true := by
  decide +kernel

theorem zeroR_bytes : span 24 4 = zeroGate true := by decide +kernel

theorem zeroR_checked :
    checkStraightLine (routineImage VerifyImage.ARM64.instructions) 96 (zeroGate true) = true := by
  decide +kernel

theorem boundR_bytes : span 28 7 = boundR := by decide +kernel

theorem boundR_checked :
    checkStraightLine (routineImage VerifyImage.ARM64.instructions) 112 boundR = true := by
  decide +kernel

theorem saveR_bytes : span 35 3 = storeWords 544 := by decide +kernel

theorem saveR_checked :
    checkStraightLine (routineImage VerifyImage.ARM64.instructions) 140 (storeWords 544) = true := by
  decide +kernel

theorem advanceSig_bytes : span 38 1 = advanceSig := by decide +kernel

theorem advanceSig_checked :
    checkStraightLine (routineImage VerifyImage.ARM64.instructions) 152 advanceSig = true := by
  decide +kernel

theorem readS_bytes : span 39 6 = loadInput .secondHalf := by decide +kernel

theorem readS_checked :
    checkStraightLine (routineImage VerifyImage.ARM64.instructions) 156 (loadInput .secondHalf) = true := by
  decide +kernel

theorem zeroS_bytes : span 45 4 = zeroGate false := by decide +kernel

theorem zeroS_checked :
    checkStraightLine (routineImage VerifyImage.ARM64.instructions) 180 (zeroGate false) = true := by
  decide +kernel

theorem boundS_bytes : span 49 7 = boundS := by decide +kernel

theorem boundS_checked :
    checkStraightLine (routineImage VerifyImage.ARM64.instructions) 196 boundS = true := by
  decide +kernel

theorem saveS_bytes : span 56 3 = storeWords 576 := by decide +kernel

theorem saveS_checked :
    checkStraightLine (routineImage VerifyImage.ARM64.instructions) 224 (storeWords 576) = true := by
  decide +kernel

theorem readE_bytes : span 59 6 = loadInput .digest := by decide +kernel

theorem readE_checked :
    checkStraightLine (routineImage VerifyImage.ARM64.instructions) 236 (loadInput .digest) = true := by
  decide +kernel

theorem reduceE_bytes : span 65 10 = reduction := by decide +kernel

theorem reduceE_checked :
    checkStraightLine (routineImage VerifyImage.ARM64.instructions) 260 reduction = true := by
  decide +kernel

theorem saveE_bytes : span 75 3 = storeWords 608 := by decide +kernel

theorem saveE_checked :
    checkStraightLine (routineImage VerifyImage.ARM64.instructions) 300 (storeWords 608) = true := by
  decide +kernel

end Crypto.P256.Verify.ARM64
