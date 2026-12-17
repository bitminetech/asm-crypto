import Proofs.KzgProofImpl.ARMCode
import Proofs.KzgBatchInverse.ARMLinked

namespace Crypto.Kzg.ProofImpl.ARM64
open Arm64 (Instr)
open Crypto.Kzg.ProofImpl.Image
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)
set_option maxRecDepth 21000
set_option maxHeartbeats 16000000

def wrapper := routineImage arm64Instructions
def callAt (off : Nat) (delta : Int) : Instr := .bl (BitVec.ofInt 64 (delta - off))

structure Fragments : Prop where
  setupOK : checkStraightLine wrapper 0 setup = true
  evaluateCallOK : decodeAt 76 = some (callAt 76 (arm64EvaluateDelta))
  domainArgsOK : checkStraightLine wrapper 80 domainArgs = true
  domainCallOK : decodeAt 84 = some (callAt 84 (arm64DomainDelta))
  startOK : checkStraightLine wrapper 88 start = true
  shiftArgsOK : checkStraightLine wrapper 92 shiftArgs = true
  shiftCallOK : decodeAt 108 = some (callAt 108 (arm64SubDelta))
  denArgsOK : checkStraightLine wrapper 112 denArgs = true
  denCallOK : decodeAt 128 = some (callAt 128 (arm64SubDelta))
  nextOK : checkStraightLine wrapper 132 next = true
  batchArgsOK : checkStraightLine wrapper 144 batchArgs = true
  batchCallOK : decodeAt 156 = some (callAt 156 (arm64BatchDelta))
  rewindOK : checkStraightLine wrapper 160 rewind = true
  probeOK : checkStraightLine wrapper 164 probe = true
  hitArgsOK : checkStraightLine wrapper 220 hitArgs = true
  hitCallOK : decodeAt 248 = some (callAt 248 (arm64QuotientDelta))
  skipOK : checkStraightLine wrapper 252 skip = true
  scaleArgsOK : checkStraightLine wrapper 256 scaleArgs = true
  scaleCallOK : decodeAt 276 = some (callAt 276 (arm64MulDelta))
  advanceOK : checkStraightLine wrapper 280 advance = true
  linearArgsOK : checkStraightLine wrapper 292 linearArgs = true
  linearCallOK : decodeAt 352 = some (callAt 352 (arm64LincombDelta))
  leaveOK : checkStraightLine wrapper 356 leave = true

theorem fragments : Fragments := by
  constructor <;> decide +kernel

end Crypto.Kzg.ProofImpl.ARM64
