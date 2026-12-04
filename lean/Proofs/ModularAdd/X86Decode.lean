import Proofs.AES128CTR.X86Code

namespace Crypto.P256.ModAdd

namespace X86_64
open X86
open Crypto.X86_64 (ByteReader byte fields immediate)

private def decodeSubtract (bytes : Array UInt8) : ByteReader Op := do
  let first ← byte bytes
  guard (0x48 ≤ first ∧ first ≤ 0x4f)
  let opcode ← byte bytes
  if opcode = 0x0f then
    guard ((← byte bytes) = 0x44)
    let operands ← fields bytes (first - 0x40)
    return .cmov .e .q operands.r operands.rm
  let f ← fields bytes (first - 0x40)
  match opcode with
  | 0x19 => return .bin .sbb .q f.rm (.reg f.r)
  | 0x2b => return .bin .sub .q (.reg f.r) f.rm
  | 0x1b => return .bin .sbb .q (.reg f.r) f.rm
  | 0x83 =>
    guard (f.ext = 3)
    return .bin .sbb .q f.rm (.imm (← immediate bytes 1))
  | _ => failure

def decodeChunk (bytes : Array UInt8) : Option Instr := do
  if let some decoded := Crypto.AES128CTR.X86_64.decodeChunk bytes then return decoded
  let (op, width) ← (decodeSubtract bytes).run 0
  return ⟨op, width⟩

end X86_64

end Crypto.P256.ModAdd
