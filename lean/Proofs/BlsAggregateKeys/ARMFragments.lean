import Proofs.BlsAggregateKeys.ARMLinked

namespace Crypto.BlsAggregateKeys.ARM64

open Arm64 (Instr State)
open Crypto.BlsAggregateKeys.Image
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.ARM64.Imported (runDecoded)

set_option maxRecDepth 21000
set_option maxHeartbeats 12000000

def callAt (off : Nat) (delta : Int) : Instr := .bl (BitVec.ofInt 64 (delta - off))


theorem calls_exact :
    validateCall = [callAt 148 arm64ValidateDelta] ∧
    addCall = [callAt 168 arm64AddDelta] := by
  decide +kernel

theorem fragments :
    checkStraightLine wrapper 0 capture = true ∧
    checkStraightLine wrapper 48 setup = true ∧
    checkStraightLine wrapper 140 validateArgs = true ∧
    Crypto.Poly1305.ARM64.decodeAt wrapper 148 = some (callAt 148 arm64ValidateDelta) ∧
    checkStraightLine wrapper 152 gate = true ∧
    checkStraightLine wrapper 156 addArgs = true ∧
    Crypto.Poly1305.ARM64.decodeAt wrapper 168 = some (callAt 168 arm64AddDelta) ∧
    checkStraightLine wrapper 172 copyNext = true ∧
    checkStraightLine wrapper 200 iterate = true ∧
    checkStraightLine wrapper 212 commit = true ∧
    checkStraightLine wrapper 296 restore = true ∧
    checkStraightLine wrapper 328 emptyList = true := by
  decide +kernel

end Crypto.BlsAggregateKeys.ARM64
