import Models.BlsFp2SqrtImage
import Proofs.AES128CTR.RISCV64Code

namespace Crypto.BlsFp2Sqrt.RISCV64

open Crypto.AES128CTR.RISCV64 (Op decodeChunk)

def code : List Op := (riscvInstructions.mapM decodeChunk).getD []

set_option maxRecDepth 16000 in
theorem exact_code : riscvInstructions.mapM decodeChunk = some code := by
  decide +kernel

end Crypto.BlsFp2Sqrt.RISCV64
