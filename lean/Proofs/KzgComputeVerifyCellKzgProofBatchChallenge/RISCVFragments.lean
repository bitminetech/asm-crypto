import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVOperations
import Proofs.RISCV64.LinkedExecution

namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
open Crypto.RISCV64.Linked (checkFragment)
open Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge
set_option maxRecDepth 27000
set_option maxHeartbeats 42000000

def referenceImages : Crypto.RISCV64.Linked.Images Unit where
  bytes := fun _ => riscvInstructions
  address := fun _ => 0
  decoder := fun _ => Crypto.P256.PointMul.RISCV64.decodeChunk


structure Fragments : Prop where
  enterOK : checkFragment referenceImages () 0 enter = true
  capacityOK : checkFragment referenceImages () 68 capacity = true
  sizeAOK : checkFragment referenceImages () 72 sizeA = true
  matchAOK : checkFragment referenceImages () 78 matchA = true
  sizeBOK : checkFragment referenceImages () 82 sizeB = true
  matchBOK : checkFragment referenceImages () 86 matchB = true
  sizeCOK : checkFragment referenceImages () 90 sizeC = true
  matchCOK : checkFragment referenceImages () 94 matchC = true
  requestOK : checkFragment referenceImages () 98 request = true
  commitExitOK : checkFragment referenceImages () 166 commitExit = true
  commitArgsOK : checkFragment referenceImages () 170 commitArgs = true
  validateCallOK : checkFragment referenceImages () 202 validateCall = true
  commitBadOK : checkFragment referenceImages () 206 commitBad = true
  commitNextOK : checkFragment referenceImages () 210 commitNext = true
  commitBackOK : checkFragment referenceImages () 212 commitBack = true
  startIndexOK : checkFragment referenceImages () 214 startIndex = true
  indexExitOK : checkFragment referenceImages () 216 indexExit = true
  readIndexOK : checkFragment referenceImages () 220 readIndex = true
  indexBadOK : checkFragment referenceImages () 230 indexBad = true
  indexNextOK : checkFragment referenceImages () 234 indexNext = true
  indexBackOK : checkFragment referenceImages () 236 indexBack = true
  indicesArgsOK : checkFragment referenceImages () 238 indicesArgs = true
  indicesCallOK : checkFragment referenceImages () 244 indicesCall = true
  indicesBadOK : checkFragment referenceImages () 248 indicesBad = true
  startProofOK : checkFragment referenceImages () 250 startProof = true
  proofExitOK : checkFragment referenceImages () 252 proofExit = true
  proofArgsOK : checkFragment referenceImages () 256 proofArgs = true
  proofCallOK : checkFragment referenceImages () 270 proofCall = true
  proofBadOK : checkFragment referenceImages () 274 proofBad = true
  proofNextOK : checkFragment referenceImages () 278 proofNext = true
  proofBackOK : checkFragment referenceImages () 280 proofBack = true
  startCellOK : checkFragment referenceImages () 282 startCell = true
  cellExitOK : checkFragment referenceImages () 284 cellExit = true
  parseArgsOK : checkFragment referenceImages () 288 parseArgs = true
  parseCallOK : checkFragment referenceImages () 306 parseCall = true
  cellBadOK : checkFragment referenceImages () 310 cellBad = true
  cellNextOK : checkFragment referenceImages () 312 cellNext = true
  cellBackOK : checkFragment referenceImages () 314 cellBack = true
  hashArgsOK : checkFragment referenceImages () 316 hashArgs = true
  hashCallOK : checkFragment referenceImages () 374 hashCall = true
  hashBadOK : checkFragment referenceImages () 378 hashBad = true
  encodeArgsOK : checkFragment referenceImages () 380 encodeArgs = true
  encodeCallOK : checkFragment referenceImages () 386 encodeCall = true
  successOK : checkFragment referenceImages () 390 success = true
  finishOK : checkFragment referenceImages () 392 finish = true
  shortSpaceOK : checkFragment referenceImages () 422 shortSpace = true
  mismatchOK : checkFragment referenceImages () 454 mismatch = true
  badCommitOK : checkFragment referenceImages () 486 badCommit = true
  badIndexOK : checkFragment referenceImages () 518 badIndex = true
  badProofOK : checkFragment referenceImages () 550 badProof = true

theorem fragments : Fragments := by
  constructor <;> decide +kernel

#print axioms fragments

end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
