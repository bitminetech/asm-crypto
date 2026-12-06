import Models.AES128GCMADImage
import Proofs.AES128CTR.ARM64Code
import Proofs.AES128GCMAE.OtherCode

namespace Crypto.AES128GCMAD

open Crypto.AES128CTR (checkedRoutine)

namespace ARM64

open Crypto.Keccak256.ARM64 (decodeChunk)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
theorem exact_layout :
    checkedRoutine decodeChunk (fun _ => 4) Crypto.Poly1305.ARM64.flow 0 instructions
      (callSites.zip [expandOffset, encryptOffset, ghashOffset, ghashOffset, ghashOffset, ctrOffset])
      0x1a4 = true := by
  decide +kernel

end ARM64

namespace X86_64

open X86 (Instr)
open Crypto.AES128CTR.X86_64 (flow)
open Crypto.AES128GCMAE.X86_64 (decodeChunk)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
theorem exact_layout :
    checkedRoutine decodeChunk Instr.len flow 0 instructions
      (callSites.zip [expandOffset, encryptOffset, ghashOffset, ghashOffset, ghashOffset, ctrOffset])
      0x22c = true := by
  decide +kernel

end X86_64

namespace RISCV64

open Crypto.AES128CTR.RISCV64 (decodeChunk Op flow)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 16000000 in
theorem exact_layout :
    checkedRoutine decodeChunk Op.width flow 0 instructions
      (callSites.zip [expandOffset, encryptOffset, ghashOffset, ghashOffset, ghashOffset, ctrOffset])
      0x2b0 = true := by
  decide +kernel

end RISCV64

end Crypto.AES128GCMAD
