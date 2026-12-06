import Models.AES128GCMAEImage
import Proofs.AES128CTR.X86Code
import Proofs.AES128CTR.RISCV64Code

namespace Crypto.AES128GCMAE.X86_64

open X86
open Crypto.AES128CTR (checkedRoutine)

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0x48, 0xc7, 0xc1, 0x10, 0, 0, 0] then some ⟨.mov .q (.reg .rcx) (.imm 16#64), 7⟩
  else Crypto.AES128CTR.X86_64.decodeChunk bytes

set_option maxRecDepth 11000 in
theorem exact_layout :
    checkedRoutine decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow 0 instructions
      (callSites.zip [expandOffset, encryptOffset, ctrOffset, ghashOffset, ghashOffset, ghashOffset]) 0x213 = true := by
  decide +kernel

end Crypto.AES128GCMAE.X86_64

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.AES128CTR (checkedRoutine)
open Crypto.AES128CTR.RISCV64 (decodeChunk Op flow)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
theorem exact_layout :
    checkedRoutine decodeChunk Op.width flow 0 instructions
      (callSites.zip [expandOffset, encryptOffset, ctrOffset, ghashOffset, ghashOffset, ghashOffset]) 0x27c = true := by
  decide +kernel

end Crypto.AES128GCMAE.RISCV64
