import Proofs.BlsAggregate.ARMCode
import Proofs.Poly1305.ARM64Replay

namespace Crypto.BlsAggregate.ARM64

open Crypto.BlsAggregate.Image

set_option maxRecDepth 28000
set_option maxHeartbeats 19000000

open Arm64 (Instr)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)

def wrapper := routineImage arm64Instructions
def callAt (off : Nat) (delta : Int) : Instr := .bl (BitVec.ofInt 64 (delta - off))

theorem calls_exact :
    parseCall = [callAt 196 arm64UncompressDelta] ∧
    addCall = [callAt 216 arm64AddDelta] ∧
    compressCall = [callAt 252 arm64CompressDelta] := by
  decide +kernel

theorem fragments :
    checkStraightLine wrapper 0 capture = true ∧
    checkStraightLine wrapper 48 setup = true ∧
    checkStraightLine wrapper 188 parseArgs = true ∧
    Crypto.Poly1305.ARM64.decodeAt wrapper 196 = some (callAt 196 arm64UncompressDelta) ∧
    checkStraightLine wrapper 200 gate = true ∧
    checkStraightLine wrapper 204 addArgs = true ∧
    Crypto.Poly1305.ARM64.decodeAt wrapper 216 = some (callAt 216 arm64AddDelta) ∧
    checkStraightLine wrapper 220 exchange = true ∧
    checkStraightLine wrapper 232 iterate = true ∧
    checkStraightLine wrapper 244 compressArgs = true ∧
    Crypto.Poly1305.ARM64.decodeAt wrapper 252 = some (callAt 252 arm64CompressDelta) ∧
    checkStraightLine wrapper 256 success = true ∧
    checkStraightLine wrapper 264 emptyList = true ∧
    checkStraightLine wrapper 272 invalidSignature = true ∧
    checkStraightLine wrapper 276 restore = true := by
  decide +kernel

#print axioms calls_exact
#print axioms fragments

end Crypto.BlsAggregate.ARM64
