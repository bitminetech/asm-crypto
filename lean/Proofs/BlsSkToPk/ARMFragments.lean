import Proofs.BlsSkToPk.ARMLinked

namespace Crypto.BlsSkToPk.ARM64

open Arm64 (Instr State)
open Crypto.BlsSkToPk.Image
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.ARM64.Imported (runDecoded)

set_option maxRecDepth 21000
set_option maxHeartbeats 12000000

def callAt (off : Nat) (delta : Int) : Instr := .bl (BitVec.ofInt 64 (delta - off))

theorem fragments :
    checkStraightLine wrapper 0 capture = true ∧
    Crypto.Poly1305.ARM64.decodeAt wrapper 48 = some (callAt 48 arm64SecretDelta) ∧
    checkStraightLine wrapper 52 gate = true ∧
    checkStraightLine wrapper 56 generatorSetup = true ∧
    checkStraightLine wrapper 68 generatorCopy = true ∧
    checkStraightLine wrapper 116 oneSetup = true ∧
    checkStraightLine wrapper 128 oneCopy = true ∧
    checkStraightLine wrapper 152 mulArgs = true ∧
    Crypto.Poly1305.ARM64.decodeAt wrapper 164 = some (callAt 164 arm64MultiplyDelta) ∧
    checkStraightLine wrapper 168 compressArgs = true ∧
    Crypto.Poly1305.ARM64.decodeAt wrapper 176 = some (callAt 176 arm64CompressDelta) ∧
    checkStraightLine wrapper 180 success = true ∧
    checkStraightLine wrapper 184 restore = true := by
  decide +kernel

theorem calls_exact :
    secretCall = [callAt 48 arm64SecretDelta] ∧
    mulCall = [callAt 164 arm64MultiplyDelta] ∧
    compressCall = [callAt 176 arm64CompressDelta] := by
  decide +kernel

end Crypto.BlsSkToPk.ARM64
