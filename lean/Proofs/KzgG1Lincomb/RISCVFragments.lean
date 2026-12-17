import Proofs.KzgG1Lincomb.RISCVCode
import Proofs.RISCV64.LinkedExecution

namespace Crypto.Kzg.G1Lincomb.RISCV64
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.Kzg.G1Lincomb.Image
set_option maxRecDepth 27000
set_option maxHeartbeats 42000000

def referenceImages : Crypto.RISCV64.Linked.Images Unit where
  bytes := fun _ => riscvInstructions
  address := fun _ => 0
  decoder := fun _ => Crypto.P256.PointMul.RISCV64.decodeChunk

structure Fragments : Prop where
  setupOK : checkFragment referenceImages () 0 setup = true
  initStartOK : checkFragment referenceImages () 66 initStart = true
  initWordOK : checkFragment referenceImages () 78 initWord = true
  initGuardOK : checkFragment referenceImages () 104 initGuard = true
  convertStartOK : checkFragment referenceImages () 108 convertStart = true
  convertArgsOK : checkFragment referenceImages () 110 convertArgs = true
  canonicalCallOK : checkFragment referenceImages () 122 canonicalCall = true
  convertNextOK : checkFragment referenceImages () 126 convertNext = true
  scanStartOK : checkFragment referenceImages () 132 scanStart = true
  scanWindowOK : checkFragment referenceImages () 140 scanWindow = true
  scanDigitOK : checkFragment referenceImages () 144 scanDigit = true
  scanNextOK : checkFragment referenceImages () 160 scanNext = true
  scanMoreOK : checkFragment referenceImages () 166 scanMore = true
  scanEndOK : checkFragment referenceImages () 170 scanEnd = true
  clearStartOK : checkFragment referenceImages () 172 clearStart = true
  clearArgsOK : checkFragment referenceImages () 182 clearArgs = true
  clearWordOK : checkFragment referenceImages () 194 clearWord = true
  clearNextOK : checkFragment referenceImages () 220 clearNext = true
  bucketStartOK : checkFragment referenceImages () 230 bucketStart = true
  bucketDigitOK : checkFragment referenceImages () 232 bucketDigit = true
  bucketArgsOK : checkFragment referenceImages () 248 bucketArgs = true
  bucketCallOK : checkFragment referenceImages () 268 bucketCall = true
  bucketCopyOK : checkFragment referenceImages () 272 bucketCopy = true
  bucketWordOK : checkFragment referenceImages () 274 bucketWord = true
  bucketNextOK : checkFragment referenceImages () 300 bucketNext = true
  runningStartOK : checkFragment referenceImages () 306 runningStart = true
  runningArgsOK : checkFragment referenceImages () 310 runningArgs = true
  runningCallOK : checkFragment referenceImages () 326 runningCall = true
  runningCopyOK : checkFragment referenceImages () 330 runningCopy = true
  runningWordOK : checkFragment referenceImages () 332 runningWord = true
  partialArgsOK : checkFragment referenceImages () 358 partialArgs = true
  partialCallOK : checkFragment referenceImages () 368 partialCall = true
  partialCopyOK : checkFragment referenceImages () 372 partialCopy = true
  partialWordOK : checkFragment referenceImages () 374 partialWord = true
  runningNextOK : checkFragment referenceImages () 400 runningNext = true
  totalArgsOK : checkFragment referenceImages () 406 totalArgs = true
  totalCallOK : checkFragment referenceImages () 416 totalCall = true
  totalCopyOK : checkFragment referenceImages () 420 totalCopy = true
  totalWordOK : checkFragment referenceImages () 422 totalWord = true
  totalGuardOK : checkFragment referenceImages () 448 totalGuard = true
  twiceStartOK : checkFragment referenceImages () 452 twiceStart = true
  twiceArgsOK : checkFragment referenceImages () 456 twiceArgs = true
  twiceCallOK : checkFragment referenceImages () 464 twiceCall = true
  twiceCopyOK : checkFragment referenceImages () 468 twiceCopy = true
  twiceWordOK : checkFragment referenceImages () 470 twiceWord = true
  twiceNextOK : checkFragment referenceImages () 496 twiceNext = true
  restartOK : checkFragment referenceImages () 502 restart = true
  successOK : checkFragment referenceImages () 504 success = true
  leaveOK : checkFragment referenceImages () 506 leave = true

theorem fragments : Fragments := by
  constructor <;> decide +kernel

end Crypto.Kzg.G1Lincomb.RISCV64
