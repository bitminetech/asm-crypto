import Proofs.BlsFp12Mul.RISCVSail
import Proofs.Poly1305.RISCV64Fragments

namespace Crypto.BlsFp12Mul.RISCV64

open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.BlsFp12Conjugate.RISCV64 (copyLoop)

def stages := plan.zip riscvCallOffsets

def argumentBytes (site : Site) := ((arguments site).map Op.width).sum

def checkStages (start : Nat) : List (Site × Nat) → Bool
  | [] => start == 158
  | (site, offset) :: tail =>
    (start + argumentBytes site == offset) &&
      checkFragment riscvInstructions start (arguments site ++ [call site offset]) &&
      checkStages (offset + 4) tail

set_option maxRecDepth 18000 in
theorem fragments :
    checkFragment riscvInstructions 0 capture = true ∧
    checkStages 62 stages = true ∧
    checkFragment riscvInstructions 158 (copyArgs ++ copyLoop) = true ∧
    checkFragment riscvInstructions 188 leave = true := by
  decide +kernel

end Crypto.BlsFp12Mul.RISCV64
