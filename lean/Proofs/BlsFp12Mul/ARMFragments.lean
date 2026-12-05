import Proofs.BlsFp12Mul.ARMCode
import Proofs.Poly1305.ARM64Linked

namespace Crypto.BlsFp12Mul.ARM64

open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt routineImage callerLeave addImm)

def stages := plan.zip arm64CallOffsets

def startOf (site : Site) (offset : Nat) : Nat := offset - 4 * (arguments site).length

def checkStages (start : Nat) : List (Site × Nat) → Bool
  | [] => start == 184
  | (site, offset) :: tail =>
    (start == startOf site offset) &&
      checkStraightLine (routineImage arm64Instructions) start (arguments site) &&
      (decodeAt (routineImage arm64Instructions) offset == some (call site offset)) &&
      checkStages (offset + 4) tail

set_option maxRecDepth 16000 in
theorem fragments :
    checkStraightLine (routineImage arm64Instructions) 0 capture = true ∧
    checkStages 44 stages = true ∧
    checkStraightLine (routineImage arm64Instructions) 184 (copyArgs ++ copy ++ callerLeave 1152) = true := by
  decide +kernel

end Crypto.BlsFp12Mul.ARM64
