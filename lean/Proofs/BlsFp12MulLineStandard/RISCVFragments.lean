import Proofs.BlsFp12MulLineStandard.RISCVSail
import Proofs.Poly1305.RISCV64Fragments

namespace Crypto.BlsFp12MulLineStandard.RISCV64

open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

def argumentBytes (site : Site) := ((arguments site).map Op.width).sum

def checkStages (start : Nat) : List (Site × Nat) → Bool
  | [] => start == 494
  | (site, offset) :: tail =>
    (start + argumentBytes site == offset) &&
      checkFragment riscvInstructions start (arguments site ++ [call site offset]) &&
      checkStages (offset + 4) tail

set_option maxRecDepth 36000 in
theorem fragments :
    checkFragment riscvInstructions 0 enter = true ∧
    checkStages 56 stages = true ∧
    checkFragment riscvInstructions 494 leave = true := by
  decide +kernel

end Crypto.BlsFp12MulLineStandard.RISCV64
