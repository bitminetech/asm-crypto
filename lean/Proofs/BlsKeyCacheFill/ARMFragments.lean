import Proofs.BlsKeyCacheFill.ARMLinked

namespace Crypto.BlsKeyCacheFill.ARM64

open Arm64 (Instr State)
open Crypto.BlsKeyCacheFill.Image
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.ARM64.Imported (runDecoded)

set_option maxRecDepth 21000
set_option maxHeartbeats 12000000

def callAt (off : Nat) (delta : Int) : Instr := .bl (BitVec.ofInt 64 (delta - off))

theorem calls_exact : validateCall = [callAt 212 arm64ValidateDelta] := by decide +kernel

theorem fragments :
    checkStraightLine wrapper 0 capture = true ∧
    checkStraightLine wrapper 60 compareCount = true ∧
    checkStraightLine wrapper 68 clipEnd = true ∧
    checkStraightLine wrapper 72 checkEnd = true ∧
    checkStraightLine wrapper 80 locate = true ∧
    checkStraightLine wrapper 112 compareKey = true ∧
    checkStraightLine wrapper 204 validateArgs = true ∧
    Crypto.Poly1305.ARM64.decodeAt wrapper 212 = some (callAt 212 arm64ValidateDelta) ∧
    checkStraightLine wrapper 216 branch = true ∧
    checkStraightLine wrapper 224 copyPoint = true ∧
    checkStraightLine wrapper 284 storeEntry = true ∧
    checkStraightLine wrapper 320 iterate = true ∧
    checkStraightLine wrapper 328 restore = true := by
  decide +kernel

end Crypto.BlsKeyCacheFill.ARM64
