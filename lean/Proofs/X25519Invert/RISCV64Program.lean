import Models.X25519InvertImage
import Models.RISCV64SailDecodeAES
import Proofs.AES128CTR.RISCV64EncryptControl

namespace Crypto.X25519.Invert.RISCV64

open Crypto.RISCV64 (Addr Reg CPU Access)
open Crypto.HMACSHA256 (Flow)
open Crypto.Keccak256 (byteLength decodeSequence instructionAt)

inductive Op where
  | core (op : Crypto.AES128CTR.RISCV64.Op)
  | shiftRight (dst source count : Reg)
  deriving DecidableEq

def Op.width : Op → Nat
  | .core op => op.width
  | .shiftRight .. => 4

def Op.step : Op → CPU → CPU
  | .core op, cpu => op.step cpu
  | .shiftRight dst src count, cpu =>
      (cpu.advance 4).put dst (cpu.reg src >>> ((cpu.reg count).setWidth 6).toNat)

def Op.accesses : Op → CPU → List Access
  | .core op, cpu => op.accesses cpu
  | .shiftRight .., cpu => [.fetch cpu.pc 4]

def decodeChunk (bytes : Array UInt8) : Option Op :=
  if bytes = #[0x33, 0x53, 0x23, 0x01] then some (.shiftRight 6 6 18)
  else (Crypto.AES128CTR.RISCV64.decodeChunk bytes).map .core

def callerInstruction (decoded : Nat × LeanRV64D.instruction) : Option Op :=
  match decoded.2 with
  | .RTYPE (count, src, dst, .SRL) =>
    some (.shiftRight (Crypto.RISCV64.SailPort.index dst)
      (Crypto.RISCV64.SailPort.index src) (Crypto.RISCV64.SailPort.index count))
  | _ => (Crypto.RISCV64.SailPort.aesInstruction decoded).map .core

/-- The existing linked multiplication uses the checked Poly1305 vocabulary.
Keep that projection on every accepted AST and extend only its missing forms. -/
def instruction (decoded : Nat × LeanRV64D.instruction) : Option Op :=
  match Crypto.RISCV64.SailPort.polyInstruction decoded with
  | some op => some (.core (.core op))
  | none => callerInstruction decoded

def flow (offset : Nat) : Op → Option Flow
  | .core op => Crypto.AES128CTR.RISCV64.flow offset op
  | .shiftRight .. => some .next

def decoded := decodeSequence decodeChunk Op.width (byteLength instructions) 0 instructions

def decodeAt := instructionAt decoded

open Crypto.AES128CTR.RISCV64 (aesCall)

def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (.core (Crypto.Poly1305.RISCV64.scalar op width))

theorem decoded_sites :
    decodeAt 0x34 = some (.core (aesCall 0x7c#64)) ∧
    decodeAt 0x5e = some (.core (aesCall 0x52#64)) ∧
    decodeAt 0x3e = some (scalar (.auipc 6 0) 4) ∧
    decodeAt 0x42 = some (scalar (.addi 6 6 0x59a#64) 4) :=
  by decide +kernel

set_option maxRecDepth 8192 in
theorem exact_layout :
    Crypto.Poly1305.linkedLayout decodeChunk Op.width flow
      0 instructions [(0x34, multiplyOffset), (0x5e, multiplyOffset)] 0xae = true := by
  decide +kernel

end Crypto.X25519.Invert.RISCV64
