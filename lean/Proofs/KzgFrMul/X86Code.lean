import Models.KzgFrMulImage
import Proofs.KzgFrSub.X86Code
import Proofs.Poly1305.X86Code

namespace Crypto.Kzg.FrMul.X86_64

open X86
open Crypto.X86_64 (ByteReader byte fields)

private def selectWithoutBorrow (bytes : Array UInt8) : ByteReader Op := do
  let rex ← byte bytes
  guard (0x48 ≤ rex ∧ rex ≤ 0x4f)
  guard ((← byte bytes) = 0x0f)
  guard ((← byte bytes) = 0x43)
  let form ← fields bytes (rex - 0x40)
  return .cmov .ae .q form.r form.rm

def decodeChunk (bytes : Array UInt8) : Option Instr := do
  if let some i := Crypto.Poly1305.X86_64.decodeChunk bytes then return i
  if let some i := Crypto.Kzg.FrSub.X86_64.decodeChunk bytes then return i
  let (op, width) ← (selectWithoutBorrow bytes).run 0
  return ⟨op, width⟩

def checkedChunk (bytes : Array UInt8) : Bool := (decodeChunk bytes).any fun i => i.len == bytes.size

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem decoded_widths : x86Instructions.all checkedChunk = true := by decide +kernel

end Crypto.Kzg.FrMul.X86_64
