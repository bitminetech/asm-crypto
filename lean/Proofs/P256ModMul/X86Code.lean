import Models.P256ModMulImage
import Proofs.KzgFrMul.X86Code

namespace Crypto.P256.ModMul.X86_64

open X86
open Crypto.Kzg.FrMul.X86_64 (decodeChunk checkedChunk)

def program : List Instr := (instructions.mapM decodeChunk).getD []

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem decoded : instructions.mapM decodeChunk = some program ∧ program.length = 288 := by
  decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem decoded_widths : instructions.all checkedChunk = true := by decide +kernel

end Crypto.P256.ModMul.X86_64
