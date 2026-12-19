import Models.Secp256k1SignImage
import Models.Secp256k1VerifyImage
import Proofs.Secp256k1ECDH.Code

namespace Crypto.Secp256k1
open Crypto.Poly1305 (linkedLayout)

set_option maxRecDepth 100000
set_option maxHeartbeats 90000000

namespace Sign.X86_64
open X86
open Crypto.ChaCha20.X86_64 (fromReg)

/-- Additional encodings in the scalar reduction, byte stores and selection loop. -/
def decodeChunk (bytes : Array UInt8) : Option Instr :=
  (ECDH.X86_64.decodeChunk bytes).or <|
    if bytes == #[0x4c, 0x0f, 0x43, 0xc0] then some ⟨.cmov .ae .q .r8 (.reg .rax), 4⟩
    else if bytes == #[0x4c, 0x0f, 0x43, 0xca] then some ⟨.cmov .ae .q .r9 (.reg .rdx), 4⟩
    else if bytes == #[0x4c, 0x0f, 0x43, 0xd1] then some ⟨.cmov .ae .q .r10 (.reg .rcx), 4⟩
    else if bytes == #[0x4c, 0x0f, 0x43, 0xde] then some ⟨.cmov .ae .q .r11 (.reg .rsi), 4⟩
    else if bytes == #[0x88, 0x5c, 0x24, 0x78] then some ⟨.mov .b (.mem (fromReg .rsp 120)) (.reg .rbx), 4⟩
    else if bytes == #[0x19, 0xed] then some ⟨.bin .sbb .d (.reg .rbp) (.reg .rbp), 2⟩
    else if bytes == #[0x0f, 0x95, 0xc0] then some ⟨.setcc .ne (.reg .rax), 3⟩
    else if bytes == #[0x40, 0x20, 0xc5] then some ⟨.bin .and .b (.reg .rbp) (.reg .rax), 3⟩
    else if bytes == #[0x83, 0xf0, 0x01] then some ⟨.bin .xor .d (.reg .rax) (.imm 1), 3⟩
    else if bytes == #[0x40, 0x0f, 0x94, 0xc5] then some ⟨.setcc .e (.reg .rbp), 4⟩
    else none

end Sign.X86_64

namespace Sign.ARM64
open SignImage.ARM64

/-- CCMP updates the condition flags and falls through. -/
def flow (offset : Nat) (instr : Arm64.Instr) : Option Crypto.HMACSHA256.Flow :=
  match instr with
  | .condCompareImm .. => some .next
  | _ => Crypto.Poly1305.ARM64.flow offset instr

theorem linux_layout :
    linkedLayout Crypto.Keccak256.ARM64.decodeChunk (fun _ => 4) Sign.ARM64.flow
      0 (instructions .linux) (callSites.zip linuxCallDeltas) 1476 = true := by
  decide +kernel

theorem windows_layout :
    linkedLayout Crypto.Keccak256.ARM64.decodeChunk (fun _ => 4) Sign.ARM64.flow
      0 (instructions .windows) (callSites.zip windowsCallDeltas) 1476 = true := by
  decide +kernel

theorem macos_layout :
    linkedLayout Crypto.Keccak256.ARM64.decodeChunk (fun _ => 4) Sign.ARM64.flow
      0 (instructions .macos) (callSites.zip macosCallDeltas) 1476 = true := by
  decide +kernel

end Sign.ARM64

namespace Sign.X86_64
open SignImage.X86_64

theorem linux_layout :
    linkedLayout Sign.X86_64.decodeChunk X86.Instr.len Crypto.AES128CTR.X86_64.flow
      0 (instructions .linux) (callSites.zip linuxCallDeltas) 2252 = true := by
  decide +kernel

theorem windows_layout :
    linkedLayout Sign.X86_64.decodeChunk X86.Instr.len Crypto.AES128CTR.X86_64.flow
      0 (instructions .windows) (callSites.zip windowsCallDeltas) 2252 = true := by
  decide +kernel

theorem macos_layout :
    linkedLayout Sign.X86_64.decodeChunk X86.Instr.len Crypto.AES128CTR.X86_64.flow
      0 (instructions .macos) (callSites.zip macosCallDeltas) 2252 = true := by
  decide +kernel

end Sign.X86_64

namespace Sign.RISCV64
open SignImage.RISCV64

theorem linked_layout :
    linkedLayout ECDH.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.Op.width Crypto.X25519.Invert.RISCV64.flow
      0 instructions (callSites.zip callDeltas) 3156 = true := by
  decide +kernel

end Sign.RISCV64

namespace Verify.ARM64
open VerifyImage.ARM64

theorem linked_layout :
    linkedLayout Crypto.Keccak256.ARM64.decodeChunk (fun _ => 4) Sign.ARM64.flow
      0 instructions (callSites.zip callDeltas) 796 = true := by
  decide +kernel

end Verify.ARM64

namespace Verify.X86_64
open VerifyImage.X86_64

theorem linked_layout :
    linkedLayout Sign.X86_64.decodeChunk X86.Instr.len Crypto.AES128CTR.X86_64.flow
      0 instructions (callSites.zip callDeltas) 1132 = true := by
  decide +kernel

end Verify.X86_64

namespace Verify.RISCV64
open VerifyImage.RISCV64

theorem linked_layout :
    linkedLayout ECDH.RISCV64.decodeChunk Crypto.X25519.Invert.RISCV64.Op.width Crypto.X25519.Invert.RISCV64.flow
      0 instructions (callSites.zip callDeltas) 1868 = true := by
  decide +kernel

end Verify.RISCV64

end Crypto.Secp256k1
