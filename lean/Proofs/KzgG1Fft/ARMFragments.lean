import Proofs.KzgG1Fft.ARMCode
import Proofs.KzgBatchInverse.ARMLinked

namespace Crypto.Kzg.G1Fft.ARM64
open Arm64 (Instr)
open Crypto.Kzg.G1Fft.Image
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)
set_option maxRecDepth 21000
set_option maxHeartbeats 16000000

def wrapper := routineImage arm64Instructions
def callAt (off : Nat) (delta : Int) : Instr := .bl (BitVec.ofInt 64 (delta - off))

structure Fragments : Prop where
  setupOK : checkStraightLine wrapper 0 setup = true
  reversalCallOK : decodeAt 52 = some (callAt 52 (arm64ReversalDelta))
  startOK : checkStraightLine wrapper 56 start = true
  stageGuardOK : checkStraightLine wrapper 64 stageGuard = true
  resetOK : checkStraightLine wrapper 68 reset = true
  indicesOK : checkStraightLine wrapper 72 indices = true
  canonicalCallOK : decodeAt 104 = some (callAt 104 (arm64CanonicalDelta))
  productArgsOK : checkStraightLine wrapper 108 productArgs = true
  productCallOK : decodeAt 132 = some (callAt 132 (arm64MulDelta))
  negArgsOK : checkStraightLine wrapper 136 negArgs = true
  negCallOK : decodeAt 144 = some (callAt 144 (arm64NegDelta))
  diffArgsOK : checkStraightLine wrapper 148 diffArgs = true
  diffCallOK : decodeAt 160 = some (callAt 160 (arm64AddDelta))
  sumArgsOK : checkStraightLine wrapper 164 sumArgs = true
  sumCallOK : decodeAt 176 = some (callAt 176 (arm64AddDelta))
  copyStartOK : checkStraightLine wrapper 180 copyStart = true
  copyOK : checkStraightLine wrapper 188 copy = true
  pairNextOK : checkStraightLine wrapper 208 pairNext = true
  stageNextOK : checkStraightLine wrapper 220 stageNext = true
  leaveOK : checkStraightLine wrapper 232 leave = true

theorem fragments : Fragments := by
  constructor <;> decide +kernel

end Crypto.Kzg.G1Fft.ARM64
