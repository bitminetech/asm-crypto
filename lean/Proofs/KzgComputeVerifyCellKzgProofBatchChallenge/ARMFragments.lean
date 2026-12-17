import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMOperations
import Proofs.KzgBatchInverse.ARMLinked

namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
open Arm64 (Instr)
open Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)
set_option maxRecDepth 21000
set_option maxHeartbeats 16000000

def wrapper := routineImage arm64Instructions

structure Fragments : Prop where
  enterOK : checkStraightLine wrapper 0 enter = true
  capacityOK : checkStraightLine wrapper 84 capacity = true
  sizeAOK : checkStraightLine wrapper 88 sizeA = true
  matchAOK : checkStraightLine wrapper 100 matchA = true
  sizeBOK : checkStraightLine wrapper 104 sizeB = true
  matchBOK : checkStraightLine wrapper 112 matchB = true
  sizeCOK : checkStraightLine wrapper 116 sizeC = true
  matchCOK : checkStraightLine wrapper 124 matchC = true
  requestOK : checkStraightLine wrapper 128 request = true
  commitTestOK : checkStraightLine wrapper 192 commitTest = true
  commitExitOK : checkStraightLine wrapper 196 commitExit = true
  commitArgsOK : checkStraightLine wrapper 200 commitArgs = true
  validateCallOK : decodeAt 220 = some (callAt 220 arm64ValidateDelta)
  commitBadOK : checkStraightLine wrapper 224 commitBad = true
  commitNextOK : checkStraightLine wrapper 228 commitNext = true
  commitBackOK : checkStraightLine wrapper 232 commitBack = true
  startIndexOK : checkStraightLine wrapper 236 startIndex = true
  indexTestOK : checkStraightLine wrapper 240 indexTest = true
  indexExitOK : checkStraightLine wrapper 244 indexExit = true
  readIndexOK : checkStraightLine wrapper 248 readIndex = true
  indexBadOK : checkStraightLine wrapper 256 indexBad = true
  indexNextOK : checkStraightLine wrapper 260 indexNext = true
  indexBackOK : checkStraightLine wrapper 264 indexBack = true
  indicesArgsOK : checkStraightLine wrapper 268 indicesArgs = true
  indicesCallOK : decodeAt 276 = some (callAt 276 arm64IndicesDelta)
  indicesBadOK : checkStraightLine wrapper 280 indicesBad = true
  startProofOK : checkStraightLine wrapper 284 startProof = true
  proofTestOK : checkStraightLine wrapper 288 proofTest = true
  proofExitOK : checkStraightLine wrapper 292 proofExit = true
  proofArgsOK : checkStraightLine wrapper 296 proofArgs = true
  proofCallOK : decodeAt 308 = some (callAt 308 arm64ValidateDelta)
  proofBadOK : checkStraightLine wrapper 312 proofBad = true
  proofNextOK : checkStraightLine wrapper 316 proofNext = true
  proofBackOK : checkStraightLine wrapper 320 proofBack = true
  startCellOK : checkStraightLine wrapper 324 startCell = true
  cellTestOK : checkStraightLine wrapper 328 cellTest = true
  cellExitOK : checkStraightLine wrapper 332 cellExit = true
  parseArgsOK : checkStraightLine wrapper 336 parseArgs = true
  parseCallOK : decodeAt 348 = some (callAt 348 arm64ParseDelta)
  cellBadOK : checkStraightLine wrapper 352 cellBad = true
  cellNextOK : checkStraightLine wrapper 356 cellNext = true
  cellBackOK : checkStraightLine wrapper 360 cellBack = true
  hashArgsOK : checkStraightLine wrapper 364 hashArgs = true
  hashCallOK : decodeAt 412 = some (callAt 412 arm64HashDelta)
  hashBadOK : checkStraightLine wrapper 416 hashBad = true
  encodeArgsOK : checkStraightLine wrapper 420 encodeArgs = true
  encodeCallOK : decodeAt 428 = some (callAt 428 arm64EncodeDelta)
  successOK : checkStraightLine wrapper 432 success = true
  finishOK : checkStraightLine wrapper 436 finish = true
  shortSpaceOK : checkStraightLine wrapper 464 shortSpace = true
  mismatchOK : checkStraightLine wrapper 496 mismatch = true
  badCommitOK : checkStraightLine wrapper 528 badCommit = true
  badIndexOK : checkStraightLine wrapper 560 badIndex = true
  badProofOK : checkStraightLine wrapper 592 badProof = true

theorem fragments : Fragments := by
  constructor <;> decide +kernel

#print axioms fragments

end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
