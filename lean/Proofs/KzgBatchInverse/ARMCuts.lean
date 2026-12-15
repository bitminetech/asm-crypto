import Proofs.KzgBatchInverse.ARMBlocks

namespace Crypto.Kzg.BatchInverse.ARM64
open Crypto.Baseline
open Crypto.Kzg.BatchInverse (Stack)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxRecDepth 18000
set_option maxHeartbeats 1600000



open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (checkStraightLine)



theorem addressStart_checked : checkStraightLine wrapper 84 (addresses .x9) = true := by
  decide +kernel

theorem cache_checked : checkStraightLine wrapper 92 savePrefix = true := by
  decide +kernel

theorem scanStart_checked : checkStraightLine wrapper 108 testForward = true := by
  decide +kernel

theorem retreat_checked : checkStraightLine wrapper 204 retreat = true := by
  decide +kernel

theorem addressEnd_checked : checkStraightLine wrapper 208 (addresses .x24) = true := by
  decide +kernel

theorem scanEnd_checked : checkStraightLine wrapper 216 testBack = true := by
  decide +kernel

theorem keepInverse_checked : checkStraightLine wrapper 320 (copyBlock .inverse) = true := by
  decide +kernel

theorem keepProduct_checked : checkStraightLine wrapper 164 (copyBlock .product) = true := by
  rw [← copy_bytes.2.2.1]
  exact fragments.saveProductOK

theorem emit_checked : checkStraightLine wrapper 288 (copyBlock .output) = true := by
  rw [← copy_bytes.2.1]
  exact fragments.saveOutputOK

end Crypto.Kzg.BatchInverse.ARM64
