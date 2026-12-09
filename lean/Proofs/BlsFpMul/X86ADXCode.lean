import Models.BlsFpMulStandardImage
import Proofs.KzgFrMul.X86Code

namespace Crypto.BlsFpMul.X86_64.ADX

open X86
open Crypto.X86_64 (ByteReader byte fields)

/-- Decode the exact BMI2 and ADX encodings emitted by the staged body. -/
private def extension (bytes : Array UInt8) : ByteReader Op := do
  let pfx ← byte bytes
  if pfx = 0xc4 then
    guard ((← byte bytes) = 0xe2)
    guard ((← byte bytes) = 0xfb)
    guard ((← byte bytes) = 0xf6)
    let form ← fields bytes 0
    return .mulx .q form.r .rax form.rm
  else
    guard (pfx = 0x66 ∨ pfx = 0xf3)
    guard ((← byte bytes) = 0x4c)
    guard ((← byte bytes) = 0x0f)
    guard ((← byte bytes) = 0x38)
    guard ((← byte bytes) = 0xf6)
    let form ← fields bytes 12
    return .adx (pfx = 0xf3) .q form.r form.rm

def decodeChunk (bytes : Array UInt8) : Option Instr := do
  if let some i := Crypto.Kzg.FrMul.X86_64.decodeChunk bytes then return i
  let (op, width) ← (extension bytes).run 0
  return ⟨op, width⟩

def checkedChunk (bytes : Array UInt8) : Bool := (decodeChunk bytes).any fun i => i.len == bytes.size

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
theorem decoded_widths : Standard.x86ADXInstructions.all checkedChunk = true := by decide +kernel

end Crypto.BlsFpMul.X86_64.ADX
