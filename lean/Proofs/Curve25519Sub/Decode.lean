import Models.Curve25519SubImage
import Proofs.X25519Add.Decode
import Proofs.AES128CTR.ARM64Registers
import Proofs.Poly1305.ARM64Replay
import Proofs.AES128CTR.X86Code
import Proofs.AES128CTR.RISCV64Code

namespace Crypto.Curve25519Sub

namespace ARM64
open Crypto.Poly1305.ARM64 (localInstruction)
open Crypto.Keccak256.ARM64 (decodeChunk)

set_option maxRecDepth 8192 in
theorem decodedWidths : instructions.length = 21 ∧
    instructions.all (fun bytes => (decodeChunk bytes).isSome) = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem keepPlatform : instructions.dropLast.all (fun bytes => (decodeChunk bytes).any
    (Crypto.AES128CTR.ARM64.preservesRegisters Crypto.AES128CTR.ARM64.nativeSaved)) = true := by
  decide +kernel

end ARM64

namespace X86_64
open X86
abbrev decodeChunk := Crypto.X25519.Add.X86_64.decodeChunk

set_option maxRecDepth 8192 in
theorem decodedWidths : instructions.length = 22 ∧
    instructions.all (fun bytes => (decodeChunk bytes).any fun i => i.len == bytes.size) = true := by
  decide +kernel

end X86_64

namespace RISCV64
open Crypto.Poly1305.RISCV64 (decodeChunk)

set_option maxRecDepth 8192 in
theorem decodedWidths : instructions.length = 54 ∧
    instructions.all (fun bytes => (decodeChunk bytes).any fun i => i.width == bytes.size) = true := by
  decide +kernel

end RISCV64

end Crypto.Curve25519Sub
