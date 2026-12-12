import Models.Ed25519PointDecodeImage
import Proofs.SHA512Block.X86SeedDirectCall

namespace Crypto.Ed25519.PointDecode.X86_64

open X86
open Crypto.SHA512Block.X86_64 (seedDecode)

def decode (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0x49, 0x0f, 0xba, 0xf3, 0x3f] then
    some ⟨.bit .btr .q (.reg .r11) (.imm 63#64), 5⟩
  else if bytes = #[0x48, 0x0b, 0x44, 0x24, 0x68] then
    some ⟨.bin .or .q (.reg .rax) (.mem {base := some .rsp, disp := 104#64}), 5⟩
  else if bytes = #[0x48, 0x0b, 0x44, 0x24, 0x70] then
    some ⟨.bin .or .q (.reg .rax) (.mem {base := some .rsp, disp := 112#64}), 5⟩
  else if bytes = #[0x48, 0x0b, 0x44, 0x24, 0x78] then
    some ⟨.bin .or .q (.reg .rax) (.mem {base := some .rsp, disp := 120#64}), 5⟩
  else if bytes = #[0xb0, 0x05] then
    some ⟨.mov .b (.reg .rax) (.imm 5#64), 2⟩
  else seedDecode bytes

set_option maxRecDepth 16384 in
theorem decoder_supported :
    instructions.all (fun bytes => (decode bytes).any (fun op => op.len == bytes.size)) = true := by
  decide +kernel

end Crypto.Ed25519.PointDecode.X86_64
