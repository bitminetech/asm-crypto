import Models.BlsFpPowStandardImage
import Proofs.BlsFpPow.RISCVCode

namespace Crypto.BlsFpPow.RISCV64.Standard

open Crypto.BlsFpPow.RISCV64 (Op)

def decodeChunk (bytes : Array UInt8) : Option Op :=
  if bytes = #[0x63, 0xc0, 0x09, 0x08] then some (.branchSigned false 128)
  else if bytes = #[0xe3, 0xd4, 0x09, 0xf8] then some (.branchSigned true (-120#13))
  else Crypto.BlsFpPow.RISCV64.decodeChunk bytes

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem operand_forms :
    (Crypto.BlsFpPow.Standard.riscvInstructions.all fun bytes => (decodeChunk bytes).any Op.valid) = true := by
  decide +kernel

end Crypto.BlsFpPow.RISCV64.Standard
