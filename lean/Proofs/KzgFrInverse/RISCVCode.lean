import Models.KzgFrInverseImage
import Proofs.X25519Invert.RISCV64Program
import Proofs.KzgFrMul.RISCVEqual

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.Keccak256 (byteLength decodeSequence instructionAt)
open Crypto.X25519.Invert.RISCV64 (Op scalar)

def decodeChunk (bytes : Array UInt8) : Option Op :=
  if bytes = #[0xb3, 0xd2, 0x32, 0x01] then some (.shiftRight 5 5 19)
  else Crypto.X25519.Invert.RISCV64.decodeChunk bytes

def decoded (image : List (Array UInt8)) :=
  decodeSequence decodeChunk Op.width (byteLength image) 0 image

def linkedInstructions := riscvInverseInstructions ++ riscvPowerInstructions
def inverseAt := instructionAt (decoded riscvInverseInstructions)
def powerAt := instructionAt (decoded riscvPowerInstructions)

private def powerOffset : Nat := (-riscvMultiplyDelta).toNat
private def inverseOffset : Nat := (-riscvPowerDelta).toNat + powerOffset

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem inverse_layout :
    Crypto.Poly1305.linkedLayout decodeChunk Op.width Crypto.X25519.Invert.RISCV64.flow inverseOffset
      riscvInverseInstructions [(riscvPowerCall, powerOffset)] 0x44 = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem power_layout :
    Crypto.Poly1305.linkedLayout decodeChunk Op.width Crypto.X25519.Invert.RISCV64.flow powerOffset
      riscvPowerInstructions [(riscvSquareCall, 0), (riscvMultiplyCall, 0)] 0xe6 = true := by decide +kernel

end Crypto.Kzg.FrInverse.RISCV64
