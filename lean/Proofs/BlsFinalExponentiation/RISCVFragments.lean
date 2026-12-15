import Proofs.BlsFinalExponentiation.Stages
import Proofs.BlsFinalExponentiation.RISCVSail
import Proofs.Poly1305.RISCV64Fragments

namespace Crypto.BlsFinalExponentiation.RISCV64

open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

def argumentBytes (site : Site) : Nat := ((arguments site).map Crypto.AES128CTR.RISCV64.Op.width).sum

def stages : List Stage :=
  (plan.zip riscvCallSites).map (fun (site, off) => ⟨site, off - argumentBytes site, off, off + 4⟩)

def checkStages (start : Nat) : List Stage → Bool
  | [] => start == 310
  | step :: tail =>
    (start == step.start) && (start + argumentBytes step.site == step.call) &&
      (step.next == step.call + 4) &&
      checkFragment riscvInstructions start (arguments step.site ++ [call step.site step.call]) &&
      checkStages step.next tail

set_option maxRecDepth 36000
set_option maxHeartbeats 3000000

theorem plan_sites : stages.map Stage.site = plan := by decide +kernel

theorem fragments :
    checkFragment riscvInstructions 0 (capture.take 18) = true ∧
    checkFragment riscvInstructions 42 ((capture.drop 18).take 2) = true ∧
    checkFragment riscvInstructions 46 (capture.drop 20) = true ∧
    checkStages 62 stages = true ∧
    checkFragment riscvInstructions 310 leave = true := by
  decide +kernel

end Crypto.BlsFinalExponentiation.RISCV64
