import Models.AES128GHASHImage
import Proofs.AES128CTR.X86Code

open AES128GHASH.Image

open X86

/-- Fixed additional x86-64 instruction encodings for this specific linked routine. -/
def x86Extra (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0x48, 0xc1, 0xf8, 0x3f] then some ⟨.shift .sar .q (.reg .rax) (.imm8 63), 4⟩
  else if bytes = #[0x4d, 0x0f, 0xa4, 0xc8, 0x01] then some ⟨.dshift .shld .q (.reg .r8) .r9 (.imm8 1), 5⟩
  else if bytes = #[0x49, 0xd1, 0xe1] then some ⟨.shift .shl .q (.reg .r9) (.imm8 1), 3⟩
  else if bytes = #[0x48, 0xf7, 0xd8] then some ⟨.un .neg .q (.reg .rax), 3⟩
  else if bytes = #[0x4d, 0x0f, 0xac, 0xf7, 0x01] then some ⟨.dshift .shrd .q (.reg .r15) .r14 (.imm8 1), 5⟩
  else none

def x86DecodeGhash (bytes : Array UInt8) : Option Instr :=
  Crypto.AES128CTR.X86_64.decodeChunk bytes <|> x86Extra bytes

theorem x86Widths : x86_64.all (fun (_, bytes) => (x86DecodeGhash bytes).any (fun i => i.len == bytes.size)) = true := by
  decide +kernel
