import Models.Secp256k1LiftXImage
import Proofs.P256PointLoad.Decode

namespace Crypto.Secp256k1.LiftX

set_option maxRecDepth 32000

namespace ARM64

def decodeChunk := Crypto.Keccak256.ARM64.decodeChunk

def decoded := LiftXImage.ARM64.instructions.mapM decodeChunk

theorem decoded_all : decoded.isSome = true := by decide +kernel

end ARM64

namespace X86_64

def decodeChunk (bytes : Array UInt8) : Option X86.Instr :=
  if bytes = #[0xa8, 0x01] then some ⟨.bin .test .b (.reg .rax) (.imm 1#64), 2⟩
  else Crypto.P256.PointLoad.X86_64.decodeChunk bytes

def decoded := LiftXImage.X86_64.instructions.mapM decodeChunk

theorem decoded_all : decoded.isSome = true := by decide +kernel

end X86_64

namespace RISCV64

def decodeChunk := Crypto.Poly1305.RISCV64.decodeChunk

def decoded := LiftXImage.RISCV64.instructions.mapM decodeChunk

theorem decoded_all : decoded.isSome = true := by decide +kernel

end RISCV64

end Crypto.Secp256k1.LiftX
