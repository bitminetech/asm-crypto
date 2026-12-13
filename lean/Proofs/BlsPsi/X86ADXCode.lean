import Models.BlsPsiImage
import Proofs.BlsFp2Sqrt.X86Code
import Proofs.BlsFpNeg.X86Code

namespace Crypto.BlsPsi.X86_64.ADX

open X86

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0x41,0x0f,0x95,0xc5] then
    some ⟨.setcc .ne (.reg .r13),4⟩
  else
    (Crypto.BlsFp2Sqrt.X86_64.decodeChunk bytes).orElse fun _ =>
      Crypto.BlsFpNeg.X86_64.decodeChunk bytes

def code : List Instr := (x86ADXInstructions.mapM decodeChunk).getD []

theorem decodes : (x86ADXInstructions.mapM decodeChunk).isSome = true := by
  decide +kernel

theorem exact_code : x86ADXInstructions.mapM decodeChunk = some code := by
  unfold code
  generalize h : x86ADXInstructions.mapM decodeChunk = out
  cases out with
  | none => have known := decodes; rw [h] at known; contradiction
  | some _ => rfl

end Crypto.BlsPsi.X86_64.ADX
