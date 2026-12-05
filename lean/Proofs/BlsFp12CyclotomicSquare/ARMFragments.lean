import Proofs.BlsFp12CyclotomicSquare.ARMInvocation

set_option autoImplicit false

namespace Crypto.BlsFp12CyclotomicSquare.ARM64

open Crypto.Poly1305.ARM64 (checkStraightLine decodeAt routineImage callerLeave)

def startOf (site : Site) (offset : Nat) : Nat := offset - 4 * (arguments site).length

def checkStages (start : Nat) : List (Site × Nat) → Bool
  | [] => start == 748
  | (site, offset) :: tail =>
    (start == startOf site offset) &&
      checkStraightLine (routineImage arm64Instructions) start (arguments site) &&
      (decodeAt (routineImage arm64Instructions) offset == some (call site offset)) &&
      checkStages (offset + 4) tail

set_option maxRecDepth 16000 in
theorem fragments :
    checkStraightLine (routineImage arm64Instructions) 0 capture = true ∧
    checkStages 40 stages = true ∧
    checkStraightLine (routineImage arm64Instructions) 748 (callerLeave 768) = true := by
  decide +kernel

theorem checked_site_bounds :
    stages.all (fun (site, offset) => decide
      (offset < 780 ∧ offset % 4 = 0 ∧ 4 * (arguments site).length ≤ offset)) = true := by
  decide +kernel

end Crypto.BlsFp12CyclotomicSquare.ARM64
