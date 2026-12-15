import Proofs.BlsEthAggregatePubkeys.ARMLinked

namespace Crypto.BlsEthAggregatePubkeys.ARM64

open Arm64 (Instr State)
open Crypto.BlsEthAggregatePubkeys.Image
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.ARM64.Imported (runDecoded)

set_option maxRecDepth 21000
set_option maxHeartbeats 12000000

def callAt (off : Nat) (delta : Int) : Instr := .bl (BitVec.ofInt 64 (delta - off))

theorem fragments :
    checkStraightLine wrapper 0 capture = true ∧
    Crypto.Poly1305.ARM64.decodeAt wrapper 40 = some (callAt 40 arm64AggregateDelta) ∧
    checkStraightLine wrapper 44 gate = true ∧
    checkStraightLine wrapper 48 compressArgs = true ∧
    Crypto.Poly1305.ARM64.decodeAt wrapper 56 = some (callAt 56 arm64CompressDelta) ∧
    checkStraightLine wrapper 60 success = true ∧
    checkStraightLine wrapper 64 restore = true := by
  decide +kernel

theorem calls_exact :
    aggregateCall = [callAt 40 arm64AggregateDelta] ∧
    compressCall = [callAt 56 arm64CompressDelta] := by
  decide +kernel

end Crypto.BlsEthAggregatePubkeys.ARM64
