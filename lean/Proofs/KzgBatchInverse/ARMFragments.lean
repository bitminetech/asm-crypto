import Proofs.KzgBatchInverse.ARMCalls
import Proofs.KzgBatchInverse.ARMLinked

namespace Crypto.Kzg.BatchInverse.ARM64

open Arm64 (Instr State)
open Crypto.Kzg.BatchInverse.Image
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.ARM64.Imported (runDecoded)

set_option maxRecDepth 21000
set_option maxHeartbeats 12000000

structure Fragments : Prop where
  initOK : checkStraightLine wrapper 0 init = true
  gateOK : checkStraightLine wrapper 76 gate = true
  forwardBodyOK : checkStraightLine wrapper 84 forwardBody = true
  forwardArgsOK : checkStraightLine wrapper 148 forwardArgs = true
  forwardCallOK : Crypto.Poly1305.ARM64.decodeAt wrapper 160 = some (callAt 160 (delta .forward))
  saveProductOK : checkStraightLine wrapper 164 saveProduct = true
  forwardStepOK : checkStraightLine wrapper 180 forwardStep = true
  inverseArgsOK : checkStraightLine wrapper 188 inverseArgs = true
  inverseCallOK : Crypto.Poly1305.ARM64.decodeAt wrapper 196 = some (callAt 196 (delta .invert))
  backGateOK : checkStraightLine wrapper 200 backGate = true
  lookupOK : checkStraightLine wrapper 204 lookup = true
  skipZeroOK : checkStraightLine wrapper 256 skipZero = true
  outputArgsOK : checkStraightLine wrapper 272 outputArgs = true
  outputCallOK : Crypto.Poly1305.ARM64.decodeAt wrapper 284 = some (callAt 284 (delta .output))
  saveOutputOK : checkStraightLine wrapper 288 saveOutput = true
  suffixArgsOK : checkStraightLine wrapper 304 suffixArgs = true
  suffixCallOK : Crypto.Poly1305.ARM64.decodeAt wrapper 316 = some (callAt 316 (delta .suffix))
  backStepOK : checkStraightLine wrapper 320 backStep = true
  restoreOK : checkStraightLine wrapper 340 restore = true

theorem fragments : Fragments := by
  constructor <;> decide +kernel

end Crypto.Kzg.BatchInverse.ARM64
