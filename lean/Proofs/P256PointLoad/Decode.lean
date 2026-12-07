import Models.P256PointLoadImage
import Proofs.BlsFpFromBytes.ARMCode
import Proofs.BlsFpFromBytes.X86Code
import Proofs.AES128CTR.X86Code
import Proofs.Poly1305.RISCV64Code

namespace Crypto.P256.PointLoad

set_option maxRecDepth 22000

namespace ARM64

def decoded := PointLoadImage.ARM64.instructions.mapM Crypto.Keccak256.ARM64.decodeChunk

theorem decoded_all : decoded.isSome = true := by decide +kernel

end ARM64

namespace X86_64

open X86
open Crypto.X86_64 (ByteReader byte fields immediate)

private def decodeByteComparison (bytes : Array UInt8) : ByteReader Op := do
  guard ((← byte bytes) = 0x80)
  let operands ← fields bytes 0
  guard (operands.ext = 7)
  return .bin .cmp .b operands.rm (.imm (← immediate bytes 1))

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  (Crypto.BlsFpFromBytes.X86_64.decodeChunk bytes).or
    ((Crypto.AES128CTR.X86_64.decodeChunk bytes).or
      ((decodeByteComparison bytes).run 0 |>.map fun (op, width) => ⟨op, width⟩))

def decoded := PointLoadImage.X86_64.instructions.mapM decodeChunk

theorem decoded_all : decoded.isSome = true := by decide +kernel

end X86_64

namespace RISCV64

def decoded := PointLoadImage.RISCV64.instructions.mapM Crypto.Poly1305.RISCV64.decodeChunk

theorem decoded_all : decoded.isSome = true := by decide +kernel

end RISCV64
end Crypto.P256.PointLoad
