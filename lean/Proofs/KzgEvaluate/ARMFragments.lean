import Proofs.KzgEvaluate.ARMCode
import Proofs.KzgBatchInverse.ARMLinked

namespace Crypto.Kzg.Evaluate.ARM64
open Arm64 (Instr)
open Crypto.Kzg.Evaluate.Image
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)
set_option maxRecDepth 21000
set_option maxHeartbeats 16000000

def wrapper := routineImage arm64Instructions
def callAt (off : Nat) (delta : Int) : Instr := .bl (BitVec.ofInt 64 (delta - off))

structure Fragments : Prop where
  setupOK : checkStraightLine wrapper 0 setup = true
  domainCallOK : decodeAt 60 = some (callAt 60 (arm64DomainDelta))
  startOK : checkStraightLine wrapper 64 start = true
  compareOK : checkStraightLine wrapper 68 compare = true
  hitCopyOK : checkStraightLine wrapper 140 hitCopy = true
  hitExitOK : checkStraightLine wrapper 168 hitExit = true
  scanNextOK : checkStraightLine wrapper 172 scanNext = true
  rewindOK : checkStraightLine wrapper 184 rewind = true
  subArgsOK : checkStraightLine wrapper 188 subArgs = true
  subCallOK : decodeAt 200 = some (callAt 200 (arm64SubDelta))
  nextOK : checkStraightLine wrapper 204 next = true
  batchArgsOK : checkStraightLine wrapper 216 batchArgs = true
  batchCallOK : decodeAt 228 = some (callAt 228 (arm64BatchDelta))
  clearOK : checkStraightLine wrapper 232 clear = true
  scaleArgsOK : checkStraightLine wrapper 248 scaleArgs = true
  scaleCallOK : decodeAt 260 = some (callAt 260 (arm64MulDelta))
  weightArgsOK : checkStraightLine wrapper 264 weightArgs = true
  weightCallOK : decodeAt 276 = some (callAt 276 (arm64MulDelta))
  addArgsOK : checkStraightLine wrapper 280 addArgs = true
  addCallOK : decodeAt 292 = some (callAt 292 (arm64AddDelta))
  copyOK : checkStraightLine wrapper 296 copy = true
  advanceOK : checkStraightLine wrapper 320 advance = true
  exponentOK : checkStraightLine wrapper 332 exponent = true
  powerArgsOK : checkStraightLine wrapper 344 powerArgs = true
  powerCallOK : decodeAt 356 = some (callAt 356 (arm64PowerDelta))
  minusArgsOK : checkStraightLine wrapper 360 minusArgs = true
  minusCallOK : decodeAt 372 = some (callAt 372 (arm64SubDelta))
  factorArgsOK : checkStraightLine wrapper 376 factorArgs = true
  factorCallOK : decodeAt 388 = some (callAt 388 (arm64MulDelta))
  reciprocalOK : checkStraightLine wrapper 392 reciprocal = true
  finishArgsOK : checkStraightLine wrapper 404 finishArgs = true
  finishCallOK : decodeAt 416 = some (callAt 416 (arm64MulDelta))
  leaveOK : checkStraightLine wrapper 420 leave = true

theorem fragments : Fragments := by
  constructor <;> decide +kernel

end Crypto.Kzg.Evaluate.ARM64
