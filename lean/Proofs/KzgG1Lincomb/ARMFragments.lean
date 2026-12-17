import Proofs.KzgG1Lincomb.ARMCode
import Proofs.KzgBatchInverse.ARMLinked

namespace Crypto.Kzg.G1Lincomb.ARM64
open Arm64 (Instr)
open Crypto.Kzg.G1Lincomb.Image
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)
set_option maxRecDepth 21000
set_option maxHeartbeats 16000000

def wrapper := routineImage arm64Instructions
def callAt (off : Nat) (delta : Int) : Instr := .bl (BitVec.ofInt 64 (delta - off))

structure Fragments : Prop where
  setupOK : checkStraightLine wrapper 0 setup = true
  initStartOK : checkStraightLine wrapper 76 initStart = true
  initWordOK : checkStraightLine wrapper 88 initWord = true
  initGuardOK : checkStraightLine wrapper 108 initGuard = true
  convertStartOK : checkStraightLine wrapper 112 convertStart = true
  convertArgsOK : checkStraightLine wrapper 116 convertArgs = true
  canonicalCallOK : decodeAt 124 = some (callAt 124 (arm64CanonicalDelta))
  convertNextOK : checkStraightLine wrapper 128 convertNext = true
  scanStartOK : checkStraightLine wrapper 140 scanStart = true
  scanWindowOK : checkStraightLine wrapper 148 scanWindow = true
  scanDigitOK : checkStraightLine wrapper 156 scanDigit = true
  scanNextOK : checkStraightLine wrapper 168 scanNext = true
  scanMoreOK : checkStraightLine wrapper 180 scanMore = true
  scanEndOK : checkStraightLine wrapper 184 scanEnd = true
  clearStartOK : checkStraightLine wrapper 188 clearStart = true
  clearArgsOK : checkStraightLine wrapper 196 clearArgs = true
  clearWordOK : checkStraightLine wrapper 208 clearWord = true
  clearNextOK : checkStraightLine wrapper 228 clearNext = true
  bucketStartOK : checkStraightLine wrapper 240 bucketStart = true
  bucketDigitOK : checkStraightLine wrapper 244 bucketDigit = true
  bucketArgsOK : checkStraightLine wrapper 256 bucketArgs = true
  bucketCallOK : decodeAt 276 = some (callAt 276 (arm64AddDelta))
  bucketCopyOK : checkStraightLine wrapper 280 bucketCopy = true
  bucketWordOK : checkStraightLine wrapper 284 bucketWord = true
  bucketNextOK : checkStraightLine wrapper 304 bucketNext = true
  runningStartOK : checkStraightLine wrapper 316 runningStart = true
  runningArgsOK : checkStraightLine wrapper 320 runningArgs = true
  runningCallOK : decodeAt 340 = some (callAt 340 (arm64AddDelta))
  runningCopyOK : checkStraightLine wrapper 344 runningCopy = true
  runningWordOK : checkStraightLine wrapper 348 runningWord = true
  partialArgsOK : checkStraightLine wrapper 368 partialArgs = true
  partialCallOK : decodeAt 384 = some (callAt 384 (arm64AddDelta))
  partialCopyOK : checkStraightLine wrapper 388 partialCopy = true
  partialWordOK : checkStraightLine wrapper 392 partialWord = true
  runningNextOK : checkStraightLine wrapper 412 runningNext = true
  totalArgsOK : checkStraightLine wrapper 420 totalArgs = true
  totalCallOK : decodeAt 436 = some (callAt 436 (arm64AddDelta))
  totalCopyOK : checkStraightLine wrapper 440 totalCopy = true
  totalWordOK : checkStraightLine wrapper 444 totalWord = true
  totalGuardOK : checkStraightLine wrapper 464 totalGuard = true
  twiceStartOK : checkStraightLine wrapper 468 twiceStart = true
  twiceArgsOK : checkStraightLine wrapper 476 twiceArgs = true
  twiceCallOK : decodeAt 492 = some (callAt 492 (arm64AddDelta))
  twiceCopyOK : checkStraightLine wrapper 496 twiceCopy = true
  twiceWordOK : checkStraightLine wrapper 500 twiceWord = true
  twiceNextOK : checkStraightLine wrapper 520 twiceNext = true
  restartOK : checkStraightLine wrapper 528 restart = true
  successOK : checkStraightLine wrapper 532 success = true
  leaveOK : checkStraightLine wrapper 536 leave = true

theorem fragments : Fragments := by
  constructor <;> decide +kernel

end Crypto.Kzg.G1Lincomb.ARM64
