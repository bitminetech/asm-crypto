import Models.X25519AddImage
import Proofs.AES128CTR.ARM64Registers
import Proofs.Poly1305.ARM64Replay
import Proofs.AES128CTR.X86Code
import Proofs.AES128CTR.RISCV64Code

namespace Crypto.X25519.Add

namespace ARM64
open Crypto.Poly1305.ARM64 (localInstruction)
open Crypto.Keccak256.ARM64 (decodeChunk)

set_option maxRecDepth 8192 in
theorem allLocal : arm64Instructions.length = 21 ∧
    arm64Instructions.all (fun bytes => (decodeChunk bytes).any localInstruction) = true := by decide +kernel

set_option maxRecDepth 8192 in
theorem keepPlatform : (arm64Instructions.dropLast).all (fun bytes => (decodeChunk bytes).any
    (Crypto.AES128CTR.ARM64.preservesRegisters Crypto.AES128CTR.ARM64.nativeSaved)) = true := by decide +kernel

end ARM64

namespace X86_64
open X86
open Crypto.X86_64 (ByteReader byte fields immediate)

private def decodeCarryArithmetic (bytes : Array UInt8) : ByteReader Op := do
  let first ← byte bytes
  guard (0x48 ≤ first ∧ first ≤ 0x4f)
  let opcode ← byte bytes
  let f ← fields bytes (first - 0x40)
  match opcode with
  | 0x19 => return .bin .sbb .q f.rm (.reg f.r)
  | 0x1b => return .bin .sbb .q (.reg f.r) f.rm
  | 0x2b => return .bin .sub .q (.reg f.r) f.rm
  | 0x83 =>
    guard (f.ext = 3)
    return .bin .sbb .q f.rm (.imm (← immediate bytes 1))
  | _ => failure

def decodeChunk (bytes : Array UInt8) : Option Instr := do
  if let some decoded := Crypto.AES128CTR.X86_64.decodeChunk bytes then return decoded
  let (op, width) ← (decodeCarryArithmetic bytes).run 0
  return ⟨op, width⟩

set_option maxRecDepth 8192 in
theorem decodedWidths : x86Instructions.length = 22 ∧
    x86Instructions.all (fun bytes => (decodeChunk bytes).any fun i => i.len == bytes.size) = true := by decide +kernel

end X86_64

namespace RISCV64
open Crypto.Poly1305.RISCV64 (decodeChunk)

set_option maxRecDepth 8192 in
theorem decodedWidths : riscvInstructions.length = 54 ∧
    riscvInstructions.all (fun bytes => (decodeChunk bytes).any fun i => i.width == bytes.size) = true := by
  decide +kernel

end RISCV64

end Crypto.X25519.Add
