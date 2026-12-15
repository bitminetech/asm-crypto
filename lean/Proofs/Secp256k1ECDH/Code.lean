import Models.Secp256k1ECDHImage
import Proofs.P256PointLoad.Decode
import Proofs.Secp256k1PointMul.Code

namespace Crypto.Secp256k1.ECDH

open Crypto.Poly1305 (linkedLayout)
open Crypto.Keccak256 (decodeSequence byteLength instructionAt)

set_option maxRecDepth 70000
set_option maxHeartbeats 42000000

namespace ARM64

open Arm64
open Crypto.Keccak256.ARM64 (decodeChunk)
open ECDHImage.ARM64

def span (start count : Nat) : List Instr :=
  (((instructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk (fun _ => 4) (byteLength instructions) 0 instructions)

theorem linked_layout :
    linkedLayout decodeChunk (fun _ => 4) Crypto.Poly1305.ARM64.flow
      0 instructions [(loadSite, loadTarget), (mulSite, mulTarget), (affineSite, affineTarget)] 264 = true := by
  decide +kernel

end ARM64

namespace X86_64

open X86
open ECDHImage.X86_64

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  if bytes == #[0x0f, 0x95, 0xc1] then some ⟨.setcc .ne (.reg .rcx), 3⟩
  else if bytes == #[0x0f, 0x92, 0xc0] then some ⟨.setcc .b (.reg .rax), 3⟩
  else if bytes == #[0x84, 0xc1] then some ⟨.bin .test .b (.reg .rcx) (.reg .rax), 2⟩
  else if bytes == #[0x83, 0xc8, 0x02] then some ⟨.bin .or .d (.reg .rax) (.imm 2), 3⟩
  else PointMul.X86_64.decodeChunk bytes

def span (start count : Nat) : List Instr :=
  (((instructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk Instr.len (byteLength instructions) 0 instructions)

theorem linked_layout :
    linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow
      0 instructions [(loadSite, loadTarget), (mulSite, mulTarget), (affineSite, affineTarget)] 316 = true := by
  decide +kernel

end X86_64

namespace RISCV64

open Crypto.X25519.Invert.RISCV64 (Op flow)
open ECDHImage.RISCV64

def decodeChunk (bytes : Array UInt8) : Option Op :=
  (Crypto.AES128CTR.RISCV64.decodeChunk bytes).map .core

def span (start count : Nat) : List Op :=
  (((instructions.drop start).take count).mapM decodeChunk).getD []

def decodeAt := instructionAt (decodeSequence decodeChunk Op.width (byteLength instructions) 0 instructions)

theorem linked_layout :
    linkedLayout decodeChunk Op.width flow
      0 instructions [(loadSite, loadTarget), (mulSite, mulTarget), (affineSite, affineTarget)] 776 = true := by
  decide +kernel

end RISCV64

end Crypto.Secp256k1.ECDH
