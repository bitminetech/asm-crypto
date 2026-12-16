import Proofs.KzgQuotientInDomain.ARMCode
import Proofs.KzgBatchInverse.ARMLinked

namespace Crypto.Kzg.QuotientInDomain.ARM64
open Arm64 (Instr)
open Crypto.Kzg.QuotientInDomain.Image
open Crypto.Poly1305.ARM64 (routineImage checkStraightLine)
set_option maxRecDepth 21000
set_option maxHeartbeats 16000000

def wrapper := routineImage arm64Instructions
def callAt (off : Nat) (delta : Int) : Instr := .bl (BitVec.ofInt 64 (delta - off))

structure Fragments : Prop where
  setupOK : checkStraightLine wrapper 0 setup = true
  domainCallOK : decodeAt 64 = some (callAt 64 (arm64DomainDelta))
  startOK : checkStraightLine wrapper 68 start = true
  subArgsOK : checkStraightLine wrapper 72 subArgs = true
  subCallOK : decodeAt 84 = some (callAt 84 (arm64SubDelta))
  mulArgsOK : checkStraightLine wrapper 88 mulArgs = true
  mulCallOK : decodeAt 100 = some (callAt 100 (arm64MulDelta))
  nextOK : checkStraightLine wrapper 104 next = true
  batchArgsOK : checkStraightLine wrapper 116 batchArgs = true
  batchCallOK : decodeAt 128 = some (callAt 128 (arm64BatchDelta))
  clearOK : checkStraightLine wrapper 132 clear = true
  diffArgsOK : checkStraightLine wrapper 148 diffArgs = true
  diffCallOK : decodeAt 164 = some (callAt 164 (arm64SubDelta))
  scaleArgsOK : checkStraightLine wrapper 168 scaleArgs = true
  scaleCallOK : decodeAt 180 = some (callAt 180 (arm64MulDelta))
  weightArgsOK : checkStraightLine wrapper 184 weightArgs = true
  weightCallOK : decodeAt 196 = some (callAt 196 (arm64MulDelta))
  addArgsOK : checkStraightLine wrapper 200 addArgs = true
  addCallOK : decodeAt 212 = some (callAt 212 (arm64AddDelta))
  copyOK : checkStraightLine wrapper 216 copy = true
  advanceOK : checkStraightLine wrapper 240 advance = true
  finishOK : checkStraightLine wrapper 252 finish = true

theorem fragments : Fragments := by
  constructor <;> decide +kernel

end Crypto.Kzg.QuotientInDomain.ARM64
