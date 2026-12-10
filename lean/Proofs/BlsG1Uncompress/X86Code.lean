import Models.BlsG1UncompressImage
import Proofs.ModularAdd.X86Decode

namespace Crypto.BlsG1Uncompress.X86_64

open X86
open Crypto.X86_64 (ByteReader byte fields immediate)

private def decodeExtra (bytes : Array UInt8) : ByteReader Op := do
  let first ← byte bytes
  let hasRex := 0x40 ≤ first && first ≤ 0x4f
  let rex := if hasRex then first - 0x40 else 0
  let opcode ← if hasRex then byte bytes else pure first
  if opcode = 0x0f then
    guard ((← byte bytes) = 0xb7 && !rex.testBit 3)
    let operands ← fields bytes rex
    return .movx .zero .d .w operands.r operands.rm
  let operands ← fields bytes rex
  let width := if rex.testBit 3 then Size.q else .d
  match opcode with
  | 0x0b => return .bin .or width (.reg operands.r) operands.rm
  | 0x3b => return .bin .cmp width (.reg operands.r) operands.rm
  | 0x80 =>
    guard (operands.ext = 4 && operands.rm.isMem)
    return .bin .and .b operands.rm (.imm (← immediate bytes 1))
  | 0xf7 =>
    guard (operands.ext = 0)
    return .bin .test width operands.rm (.imm (← immediate bytes 4))
  | _ => failure

def decodeChunk (bytes : Array UInt8) : Option Instr := do
  if let some instr := Crypto.P256.ModAdd.X86_64.decodeChunk bytes then return instr
  let (op, length) ← (decodeExtra bytes).run 0
  guard (length = bytes.size)
  return ⟨op, length⟩

def code : List Instr := x86Instructions.filterMap decodeChunk

set_option maxRecDepth 15000 in
set_option maxHeartbeats 1800000 in
theorem exact_code : x86Instructions.mapM decodeChunk = some code := by
  decide +kernel

end Crypto.BlsG1Uncompress.X86_64
