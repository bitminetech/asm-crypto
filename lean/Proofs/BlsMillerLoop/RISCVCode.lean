import Models.BlsMillerLoopImage
import Proofs.BlsFp12CyclotomicPow.RISCVCode

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.BlsMillerLoop.Image
open Crypto.BlsFp12CyclotomicPow.RISCV64 (Op)
open Crypto.Keccak256 (byteLength decodeSequence instructionAt)

/-- Use the same signed branch and register shift operations as the Fp12 power loop.
    The generated Sail proof checks the operand fields against the linked bytes. -/
def decodeChunk (bytes : Array UInt8) : Option Op :=
  if bytes = #[0xb3, 0xdc, 0x6a, 0x01] then some (.shiftRight 25 21 22)
  else if bytes = #[0x63, 0x43, 0x0b, 0x00] then some (.branchNegative 22 6#64)
  else (Crypto.Poly1305.RISCV64.decodeChunk bytes).map .core

def decoded := decodeSequence decodeChunk Op.width (byteLength riscvInstructions) 0 riscvInstructions
def decodeAt := instructionAt decoded

def call (delta : Int) (offset : Nat) : Op :=
  .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (delta - offset)))))

theorem wrapper_decodes : decoded.isSome = true := by decide +kernel

theorem linked_sites :
    decodeAt 212 = some (call riscvSquareDelta 212) ∧
    decodeAt 262 = some (call riscvDoubleDelta 262) ∧
    decodeAt 276 = some (call riscvAddDelta 276) ∧
    decodeAt 288 = some (call riscvMulLineDelta 288) ∧
    decodeAt 0x14e = some (.shiftRight 25 21 22) ∧
    decodeAt 0x15c = some (.branchNegative 22 6#64) := by decide +kernel

#print axioms wrapper_decodes
#print axioms linked_sites

end Crypto.BlsMillerLoop.RISCV64
