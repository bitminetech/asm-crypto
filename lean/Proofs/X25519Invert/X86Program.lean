import Models.X25519InvertImage
import Proofs.X25519MulStandard.X86Native

namespace Crypto.X25519.Invert.X86_64

open X86
open Crypto.Keccak256 (instructionAt decodeSequence)
open Crypto.Keccak256 (byteLength)

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0x48, 0xd3, 0xe8] then some ⟨.shift .shr .q (.reg .rax) .cl, 3⟩
  else if bytes = #[0xa8, 0x01] then some ⟨.bin .test .b (.reg .rax) (.imm 1), 2⟩
  else if bytes = #[0x7d, 0x93] then some ⟨.jcc .ge (-109#64), 2⟩
  else Crypto.Poly1305.X86_64.decodeChunk bytes

def decoded :=
  decodeSequence decodeChunk Instr.len (byteLength instructions) 0 instructions

def decodeAt := instructionAt decoded

theorem decoded_sites :
    decodeAt 0x4b = some ⟨.call (.rel 0x90#64), 5⟩ ∧
    decodeAt 0x77 = some ⟨.call (.rel 0x64#64), 5⟩ ∧
    decodeAt 0x57 = some ⟨.lea .q .rdx {ripRel := true, disp := 0x442#64}, 7⟩ :=
  by decide +kernel

set_option maxRecDepth 8192 in
theorem exact_layout :
    Crypto.Poly1305.linkedLayout decodeChunk Instr.len Crypto.Poly1305.X86_64.flow
      0 instructions [(0x4b, multiplyOffset), (0x77, multiplyOffset)] 0xdc = true := by
  decide +kernel

end Crypto.X25519.Invert.X86_64
