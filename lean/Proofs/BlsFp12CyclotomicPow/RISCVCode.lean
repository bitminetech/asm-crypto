import Models.BlsFp12CyclotomicPowImage
import Models.RISCV64SailDecodePoly
import Proofs.BlsFp12CyclotomicPow.RISCVSeek

set_option autoImplicit false
set_option maxRecDepth 12000

namespace Crypto.BlsFp12CyclotomicPow.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.RISCV64.SailPort (index)
open Crypto.Keccak256 (byteLength decodeSequence instructionAt)

inductive Op where
  | core (op : Crypto.Poly1305.RISCV64.Op)
  | shiftRight (dst src count : Reg)
  | branchNonnegative (src : Reg) (offset : Addr)
  | branchNegative (src : Reg) (offset : Addr)
  deriving DecidableEq

def Op.width : Op → Nat
  | .core op => op.width
  | .shiftRight .. | .branchNegative .. | .branchNonnegative .. => 4

def Op.step : Op → CPU → CPU
  | .core op, s => op.step s
  | .shiftRight dst src count, s => (s.advance 4).put dst (s.reg src >>> ((s.reg count).setWidth 6).toNat)
  | .branchNonnegative src offset, s =>
      if 0 ≤ (s.reg src).toInt then { s with pc := s.pc + offset } else s.advance 4
  | .branchNegative src offset, s =>
      if (s.reg src).toInt < 0 then { s with pc := s.pc + offset } else s.advance 4

def decodeChunk (bytes : Array UInt8) : Option Op :=
  if bytes = #[0xb3, 0xd2, 0x49, 0x01] then some (.shiftRight 5 19 20)
  else if bytes = #[0x63, 0x44, 0x0a, 0x02] then some (.branchNegative 20 40#64)
  else if bytes = #[0xe3, 0x50, 0x0a, 0xfe] then some (.branchNonnegative 20 (-32#64))
  else (Crypto.Poly1305.RISCV64.decodeChunk bytes).map .core

def sailInstruction (decoded : Nat × LeanRV64D.instruction) : Option Op :=
  match decoded.2 with
  | .BTYPE (offset, .Regidx 0#5, src, .BLT) => some (.branchNegative (index src) (offset.signExtend 64))
  | .BTYPE (offset, .Regidx 0#5, src, .BGE) => some (.branchNonnegative (index src) (offset.signExtend 64))
  | .RTYPE (count, src, dst, .SRL) => some (.shiftRight (index dst) (index src) (index count))
  | _ => (Crypto.RISCV64.SailPort.polyInstruction decoded).map .core

def decoded := decodeSequence decodeChunk Op.width (byteLength riscvInstructions) 0 riscvInstructions
def decodeAt := instructionAt decoded

def callSquare : Op :=
  .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (riscvSquareDelta - riscvSquareOffset)))))

def callMultiply : Op :=
  .core (.core (.core (.jal 1#5 (BitVec.ofInt 64 (riscvMultiplyDelta - riscvMultiplyOffset)))))

theorem wrapper_decodes : decoded.isSome = true := by decide +kernel

theorem linked_sites :
    decodeAt 0x9a = some (.shiftRight 5 19 20) ∧
    decodeAt 0xa8 = some (.branchNegative 20 40#64) ∧
    decodeAt riscvSquareOffset = some callSquare ∧
    decodeAt 0xb4 = some (.shiftRight 5 19 20) ∧
    decodeAt riscvMultiplyOffset = some callMultiply ∧
    decodeAt 0xcc = some (.branchNonnegative 20 (-32#64)) := by
  decide +kernel

end Crypto.BlsFp12CyclotomicPow.RISCV64
