import Models.KzgFrPowImage
import Proofs.KzgFrInverse.RISCVCode

set_option maxRecDepth 16000
set_option maxHeartbeats 12000000

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.Keccak256 (byteLength decodeSequence instructionAt)
open Crypto.X25519.Invert.RISCV64 (Op)

def decodeChunk := Crypto.Kzg.FrInverse.RISCV64.decodeChunk

def decoded (image : List (Array UInt8)) := decodeSequence decodeChunk Op.width (byteLength image) 0 image

def powerAt := instructionAt (decoded riscvInstructions)

theorem all_decoded : (riscvInstructions.all fun bytes => (decodeChunk bytes).isSome) = true := by
  decide +kernel

theorem power_layout :
    Crypto.Poly1305.linkedLayout decodeChunk Op.width Crypto.X25519.Invert.RISCV64.flow (-riscvMultiplyDelta).toNat
      riscvInstructions [(riscvSquareCall, 0), (riscvMultiplyCall, 0)] 0x104 = true := by
  decide +kernel

end Crypto.Kzg.FrPow.RISCV64
