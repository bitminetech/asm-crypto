import Proofs.BlsG2Affine.RISCVSail
import Proofs.Poly1305.RISCV64Fragments

namespace Crypto.BlsG2Affine.RISCV64

open Crypto.AES128CTR.RISCV64 (Op)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

def argumentBytes (site : Site) := ((arguments site).map Op.width).sum

def afterBytes (site : Site) : Nat := ((afterCall site).map Op.width).sum

def stages := calls.zip riscvCallOffsets

def checkStages (start : Nat) : List (Site × Nat) → Bool
  | [] => start == 132
  | (site, offset) :: tail =>
    (start + argumentBytes site == offset) &&
      checkFragment riscvInstructions start (arguments site ++ [call site offset]) &&
      checkStages (offset + 4 + afterBytes site) tail

set_option maxRecDepth 18000 in
theorem fragments :
    checkFragment riscvInstructions 0 enter = true ∧
    checkStages 32 stages = true ∧
    checkFragment riscvInstructions 132 leave = true := by
  decide +kernel

end Crypto.BlsG2Affine.RISCV64
