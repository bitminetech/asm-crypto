import Models.BlsG1InSubgroupImage
import Proofs.P256PointMul.Code
import Proofs.KzgFrInverse.X86Code
import Proofs.BlsG1Add.X86SelectCode

namespace Crypto.BlsG1InSubgroup

open Crypto.BlsG1InSubgroup.Image
open Crypto.Poly1305 (linkedLayout)

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

namespace X86_64

open X86

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0x41, 0x0f, 0x94, 0xc4] then some ⟨.setcc .e (.reg .r12), 4⟩
  else if bytes = #[0x41, 0x0f, 0x95, 0xc5] then some ⟨.setcc .ne (.reg .r13), 4⟩
  else if bytes = #[0x0f, 0x94, 0xc0] then some ⟨.setcc .e (.reg .rax), 3⟩
  else if bytes = #[0x41, 0x20, 0xc5] then some ⟨.bin .and .b (.reg .r13) (.reg .rax), 3⟩
  else if bytes = #[0x44, 0x20, 0xe8] then some ⟨.bin .and .b (.reg .rax) (.reg .r13), 3⟩
  else if bytes = #[0x44, 0x08, 0xe0] then some ⟨.bin .or .b (.reg .rax) (.reg .r12), 3⟩
  else if bytes = #[0x0f, 0xb6, 0xc0] then some ⟨.movx .zero .d .b .rax (.reg .rax), 3⟩
  else (Crypto.Kzg.FrInverse.X86_64.decodeChunk bytes).orElse
    (fun _ => Crypto.BlsG1Add.X86_64.decodeSelectChunk bytes)

def noConditionalBranch (bytes : Array UInt8) : Bool :=
  (decodeChunk bytes).any fun instruction =>
    match instruction.op with
    | .jcc .. => false
    | _ => true

def callTargets (pointMul fieldMul fieldAdd : Int) : List Int :=
  List.replicate 2 pointMul ++ List.replicate 9 fieldMul ++ [fieldAdd]

theorem baseline_layout :
    linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow 0 x86Instructions
      (x86Calls.zip (callTargets x86MulPointDelta x86MulFieldDelta x86AddFieldDelta)) 651 = true ∧
    x86Instructions.all noConditionalBranch = true := by
  decide +kernel

theorem adx_layout :
    linkedLayout decodeChunk Instr.len Crypto.AES128CTR.X86_64.flow 0 x86ADXInstructions
      (x86ADXCalls.zip (callTargets x86ADXMulPointDelta x86ADXMulFieldDelta x86ADXAddFieldDelta)) 651 = true ∧
    x86ADXInstructions.all noConditionalBranch = true := by
  decide +kernel

end X86_64

namespace RISCV64

theorem layout :
    linkedLayout Crypto.P256.PointMul.RISCV64.decodeChunk
      Crypto.X25519.Invert.RISCV64.Op.width Crypto.X25519.Invert.RISCV64.flow 0 riscvInstructions
      (riscvCalls.zip (X86_64.callTargets riscvMulPointDelta riscvMulFieldDelta riscvAddFieldDelta)) 350 = true := by
  decide +kernel

end RISCV64

end Crypto.BlsG1InSubgroup
