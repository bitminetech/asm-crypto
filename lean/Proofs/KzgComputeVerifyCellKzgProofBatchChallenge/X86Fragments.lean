import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Operations
import Proofs.BlsG1Mul.X86StandardChildCalls
import Proofs.BlsG1Mul.X86StandardAmbient

namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.Linked (Family LinkedReplay)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64.FieldReplay (loaded fetch_loaded)
open Crypto.Poly1305.X86_64 (CodeAuthority DataGrants localAccesses operationChecked operation_checked execute_live_before)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Keccak256 (byteLength)
open Crypto.P256.PointMul.X86_64 (ParentForm observes)
open Crypto.BlsG1Mul.Standard.X86_64 (callAt called call_effect observes_eq parentTrace)
open Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge

set_option maxRecDepth 21000
set_option maxHeartbeats 45000000

def supported (i : Instr) : Bool :=
  operationChecked i.op ||
    decide (i = ⟨.shift .shr .q (.reg .rcx) (.imm8 13#8), 4⟩) ||
    decide (i = ⟨.shift .shl .q (.reg .rdi) (.imm8 11#8), 4⟩)

def checkFragment : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    decide (decodeAt off = some i ∧ off + i.len ≤ byteLength x86Instructions ∧ off < 2 ^ 64) &&
      supported i && (tail.isEmpty || Crypto.X86_64.linear i) && checkFragment (off + i.len) tail


structure Fragments : Prop where
  enterOK : checkFragment 0 enter = true
  capacityOK : checkFragment 68 capacity = true
  sizeAOK : checkFragment 74 sizeA = true
  matchAOK : checkFragment 88 matchA = true
  sizeBOK : checkFragment 94 sizeB = true
  matchBOK : checkFragment 98 matchB = true
  sizeCOK : checkFragment 104 sizeC = true
  matchCOK : checkFragment 108 matchC = true
  requestOK : checkFragment 114 request = true
  commitTestOK : checkFragment 202 commitTest = true
  commitExitOK : checkFragment 211 commitExit = true
  commitArgsOK : checkFragment 213 commitArgs = true
  validateCallOK : decodeAt 232 = some (callAt 232 x86ValidateDelta)
  commitBadOK : checkFragment 237 commitBad = true
  commitNextOK : checkFragment 246 commitNext = true
  commitBackOK : checkFragment 252 commitBack = true
  startIndexOK : checkFragment 254 startIndex = true
  indexTestOK : checkFragment 256 indexTest = true
  indexExitOK : checkFragment 261 indexExit = true
  readIndexOK : checkFragment 263 readIndex = true
  indexBadOK : checkFragment 272 indexBad = true
  indexNextOK : checkFragment 278 indexNext = true
  indexBackOK : checkFragment 282 indexBack = true
  indicesArgsOK : checkFragment 284 indicesArgs = true
  indicesCallOK : decodeAt 292 = some (callAt 292 x86IndicesDelta)
  indicesBadOK : checkFragment 297 indicesBad = true
  startProofOK : checkFragment 306 startProof = true
  proofTestOK : checkFragment 315 proofTest = true
  proofExitOK : checkFragment 325 proofExit = true
  proofArgsOK : checkFragment 327 proofArgs = true
  proofCallOK : decodeAt 338 = some (callAt 338 x86ValidateDelta)
  proofBadOK : checkFragment 343 proofBad = true
  proofNextOK : checkFragment 352 proofNext = true
  proofBackOK : checkFragment 358 proofBack = true
  startCellOK : checkFragment 360 startCell = true
  cellTestOK : checkFragment 369 cellTest = true
  cellExitOK : checkFragment 379 cellExit = true
  parseArgsOK : checkFragment 381 parseArgs = true
  parseCallOK : decodeAt 405 = some (callAt 405 x86ParseDelta)
  cellBadOK : checkFragment 410 cellBad = true
  cellNextOK : checkFragment 415 cellNext = true
  cellBackOK : checkFragment 421 cellBack = true
  hashArgsOK : checkFragment 423 hashArgs = true
  hashCallOK : decodeAt 461 = some (callAt 461 x86HashDelta)
  hashBadOK : checkFragment 466 hashBad = true
  encodeArgsOK : checkFragment 471 encodeArgs = true
  encodeCallOK : decodeAt 480 = some (callAt 480 x86EncodeDelta)
  successOK : checkFragment 485 success = true
  finishOK : checkFragment 490 finish = true
  shortSpaceOK : checkFragment 505 shortSpace = true
  mismatchOK : checkFragment 525 mismatch = true
  badCommitOK : checkFragment 545 badCommit = true
  badIndexOK : checkFragment 565 badIndex = true
  badProofOK : checkFragment 585 badProof = true

theorem fragments : Fragments := by
  constructor <;> decide +kernel

#print axioms fragments

end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
