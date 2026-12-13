import Models.BlsG2CompressImage
import Proofs.ModularAdd.X86Decode
import Proofs.BlsFp2Sgn0.X86Code

namespace Crypto.BlsG2Compress.X86_64.ADX

open X86
open Crypto.ChaCha20.X86_64 (fromReg)

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0x08, 0x45, 0x00] then
    some ⟨.bin .or .b (.mem (fromReg .rbp)) (.reg .rax), 3⟩
  else if bytes = #[0x48, 0x0b, 0x01] then some (Crypto.BlsFp2Sgn0.X86_64.foldWord[0]!)
  else Crypto.P256.ModAdd.X86_64.decodeChunk bytes

def code : List Instr := x86ShaInstructions.filterMap decodeChunk

set_option maxRecDepth 15000 in
theorem exact_code : x86ShaInstructions.mapM decodeChunk = some code := by decide +kernel

end Crypto.BlsG2Compress.X86_64.ADX
