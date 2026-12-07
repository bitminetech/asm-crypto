import Models.SHA512BlocksImage
import Proofs.Poly1305.X86Code
import Models.SHA512SeedImage

namespace Crypto.SHA512Block.X86_64

open X86
open Crypto.X86_64 (ByteReader byte fields immediate)

private def implicitRotate (bytes : Array UInt8) : ByteReader Op := do
  let rexByte ← byte bytes
  guard (0x48 ≤ rexByte ∧ rexByte ≤ 0x4f)
  guard ((← byte bytes) = 0xd1)
  let field ← fields bytes (rexByte - 0x40)
  guard (field.ext = 1)
  let .reg target := field.rm | failure
  return .rot .ror .q (.reg target) (.imm8 1#8)

def decodeChunk (bytes : Array UInt8) : Option Instr := do
  if let some routine := Crypto.Poly1305.X86_64.decodeChunk bytes then return routine
  if bytes[0]? = some 0x0f ∧ bytes[1]? = some 0x85 then
    let (displacement, width) ← (immediate bytes 4).run 2
    return ⟨.jcc .ne displacement, width⟩
  let (instruction, width) ← (implicitRotate bytes).run 0
  return ⟨instruction, width⟩

set_option maxRecDepth 8192 in
theorem blocks_decode_widths : Crypto.SHA512Blocks.Image.X86_64.all (fun bytes =>
    (decodeChunk bytes).any (fun i => i.len == bytes.size)) = true := by decide +kernel

end Crypto.SHA512Block.X86_64
