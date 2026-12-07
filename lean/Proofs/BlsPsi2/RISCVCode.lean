import Models.BlsPsi2Image
import Proofs.AES128CTR.RISCV64Code

namespace Crypto.BlsPsi2.RISCV64

open Crypto.AES128CTR.RISCV64 (Op decodeChunk)

def code : List Op := (riscvInstructions.mapM decodeChunk).getD []

theorem decodes : (riscvInstructions.mapM decodeChunk).isSome = true := by
  decide +kernel

theorem exact_code : riscvInstructions.mapM decodeChunk = some code := by
  unfold code
  generalize h : riscvInstructions.mapM decodeChunk = out
  cases out with
  | none => have known := decodes; rw [h] at known; contradiction
  | some _ => rfl

end Crypto.BlsPsi2.RISCV64
