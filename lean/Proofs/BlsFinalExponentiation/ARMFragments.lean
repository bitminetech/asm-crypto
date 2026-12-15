import Proofs.BlsFinalExponentiation.Stages
import Proofs.BlsFinalExponentiation.ARMCode
import Proofs.Poly1305.ARM64Linked

namespace Crypto.BlsFinalExponentiation.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt routineImage callerLeave addImm)

def argumentBytes (site : Site) : Nat := 4 * (arguments site).length

def stages : List Stage :=
  (plan.zip arm64CallSites).map (fun (site, off) => ⟨site, off - argumentBytes site, off, off + 4⟩)

def checkStages (start : Nat) : List Stage → Bool
  | [] => start == 348
  | step :: tail =>
    (start == step.start) && (start + argumentBytes step.site == step.call) &&
      (step.next == step.call + 4) &&
      checkStraightLine (routineImage arm64Instructions) start (arguments step.site) &&
      (decodeAt (routineImage arm64Instructions) step.call == some (call step.site step.call)) &&
      checkStages step.next tail

set_option maxRecDepth 36000
set_option maxHeartbeats 3000000

theorem plan_sites : stages.map Stage.site = plan := by decide +kernel

theorem fragments :
    checkStraightLine (routineImage arm64Instructions) 0 (capture.take 9) = true ∧
    decodeAt (routineImage arm64Instructions) 36 = some (.bCond .CS 12) ∧
    decodeAt (routineImage arm64Instructions) 40 = some (.moveWide .W64 .MOVZ .x0 1 0) ∧
    decodeAt (routineImage arm64Instructions) 44 = some (.b 304) ∧
    checkStraightLine (routineImage arm64Instructions) 48 (capture.drop 12) = true ∧
    checkStages 64 stages = true ∧
    checkStraightLine (routineImage arm64Instructions) 348 (Crypto.HMACSHA256.ARM64.restoreCode 96#64) = true := by
  decide +kernel

end Crypto.BlsFinalExponentiation.ARM64
