import Proofs.Ed25519Verify.X86Image
import Proofs.Ed25519PointDecode.X86Code
import Proofs.BlsFpAdd.X86StandardCode

namespace Crypto.Ed25519.Verify.X86_64

open X86
open Crypto.X86_64 (ByteReader byte fields)

private def signatureVectorLoad (bytes : Array UInt8) : ByteReader Op := do
  guard ((← byte bytes) = 0xf3)
  guard ((← byte bytes) = 0x41)
  guard ((← byte bytes) = 0x0f)
  guard ((← byte bytes) = 0x6f)
  let f ← fields bytes 1
  match f.rm with
  | .mem address => return .vload .dqu XmmReg.all[f.ext]! address
  | _ => failure

def decode (bytes : Array UInt8) : Option Instr := do
  if bytes = #[0x0f, 0x94, 0xc0] then return ⟨.setcc .e (.reg .rax), 3⟩
  if bytes = #[0x0f, 0xb6, 0xc0] then return ⟨.movx .zero .d .b .rax (.reg .rax), 3⟩
  if bytes = #[0x90] then return ⟨.nop none, 1⟩
  if let some (op, len) := (signatureVectorLoad bytes).run 0 then return ⟨op, len⟩
  if let some i := PointDecode.X86_64.decode bytes then return i
  if let some i := Crypto.ChaCha20.X86_64.decodeChunk bytes then return i
  Crypto.BlsFpAdd.X86_64.Standard.decode bytes

set_option maxRecDepth 16384 in
theorem all_decode :
    image.all (fun bytes => (decode bytes).any (fun i => i.len == bytes.size)) = true := by
  decide +kernel

end Crypto.Ed25519.Verify.X86_64
