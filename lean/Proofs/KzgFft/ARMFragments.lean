import Proofs.KzgFft.ARMCode
import Proofs.KzgBatchInverse.ARMLinked

namespace Crypto.Kzg.Fft.ARM64
open Arm64 (Instr)
open Crypto.Kzg.Fft.Image
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)
set_option maxRecDepth 21000
set_option maxHeartbeats 16000000

def wrapper := routineImage arm64Instructions
def callAt (off : Nat) (delta : Int) : Instr := .bl (BitVec.ofInt 64 (delta - off))

open Crypto.Poly1305.ARM64 (localInstruction sequential)

def shift : Instr → Bool
  | .dataProc2 .W64 .LSRV .. | .dataProc2 .W64 .LSLV .. => true
  | _ => false

def linearCheck : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (Crypto.Poly1305.ARM64.decodeAt wrapper off = some i ∧ off < 2^64) &&
    (localInstruction i || shift i) && (tail.isEmpty || sequential i || shift i) &&
    linearCheck (off+4) tail

structure Fragments : Prop where
  setupOK : linearCheck 0 setup = true
  reversalCallOK : decodeAt 52 = some (callAt 52 (arm64ReversalDelta))
  startOK : linearCheck 56 start = true
  stageGuardOK : linearCheck 64 stageGuard = true
  resetOK : linearCheck 68 reset = true
  indicesOK : linearCheck 72 indices = true
  directionOK : linearCheck 120 direction = true
  invertIndexOK : linearCheck 124 invertIndex = true
  productArgsOK : linearCheck 136 productArgs = true
  productCallOK : decodeAt 148 = some (callAt 148 (arm64MulDelta))
  diffArgsOK : linearCheck 152 diffArgs = true
  diffCallOK : decodeAt 164 = some (callAt 164 (arm64SubDelta))
  sumArgsOK : linearCheck 168 sumArgs = true
  sumCallOK : decodeAt 180 = some (callAt 180 (arm64AddDelta))
  copyOK : linearCheck 184 copy = true
  pairNextOK : linearCheck 212 pairNext = true
  stageNextOK : linearCheck 224 stageNext = true
  inverseGuardOK : linearCheck 236 inverseGuard = true
  halfWriteOK : linearCheck 240 halfWrite = true
  doubleArgsOK : linearCheck 264 doubleArgs = true
  doubleCallOK : decodeAt 276 = some (callAt 276 (arm64AddDelta))
  scaleStartOK : linearCheck 280 scaleStart = true
  scaleArgsOK : linearCheck 284 scaleArgs = true
  scaleCallOK : decodeAt 296 = some (callAt 296 (arm64MulDelta))
  scaleCopyOK : linearCheck 300 scaleCopy = true
  scaleNextOK : linearCheck 320 scaleNext = true
  leaveOK : linearCheck 332 leave = true

theorem fragments : Fragments := by
  constructor <;> decide +kernel

end Crypto.Kzg.Fft.ARM64
