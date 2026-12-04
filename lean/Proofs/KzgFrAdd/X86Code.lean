import Models.KzgFrAddImage
import Proofs.KzgFrSub.X86Code

namespace Crypto.Kzg.FrAdd.X86_64

open X86
open Crypto.Kzg.FrSub.X86_64 (decodeChunk loadInputs stores)
open Crypto.ChaCha20.X86_64 (fromReg relative returnInstr)

def sumCode : List Instr := loadInputs ++
  [⟨.bin .add .q (.reg .rax) (.mem (fromReg .rdx 0)), 3⟩,
   ⟨.bin .adc .q (.reg .rcx) (.mem (fromReg .rdx 8)), 4⟩,
   ⟨.bin .adc .q (.reg .r8) (.mem (fromReg .rdx 16)), 4⟩,
   ⟨.bin .adc .q (.reg .r9) (.mem (fromReg .rdx 24)), 4⟩]

def saveSum : List Instr :=
  [⟨.mov .q (.reg .rsi) (.reg .rax), 3⟩,
   ⟨.mov .q (.reg .rdx) (.reg .rcx), 3⟩,
   ⟨.mov .q (.reg .r10) (.reg .r8), 3⟩,
   ⟨.mov .q (.reg .r11) (.reg .r9), 3⟩]

def pool (offset after : Nat) : Operand :=
  .mem (relative (BitVec.ofNat 64 (x86ModulusOffset + offset - after)))

def subtractModulus : List Instr :=
  [⟨.bin .sub .q (.reg .rax) (pool 0 49), 7⟩,
   ⟨.bin .sbb .q (.reg .rcx) (pool 8 56), 7⟩,
   ⟨.bin .sbb .q (.reg .r8) (pool 16 63), 7⟩,
   ⟨.bin .sbb .q (.reg .r9) (pool 24 70), 7⟩]

def selectResult : List Instr :=
  [⟨.cmov .b .q .rax (.reg .rsi), 4⟩,
   ⟨.cmov .b .q .rcx (.reg .rdx), 4⟩,
   ⟨.cmov .b .q .r8 (.reg .r10), 4⟩,
   ⟨.cmov .b .q .r9 (.reg .r11), 4⟩]

def program : List Instr := sumCode ++ saveSum ++ subtractModulus ++ selectResult ++ stores ++ [returnInstr]

set_option maxRecDepth 8192 in
theorem exact_program : x86Instructions.mapM decodeChunk = some program := by
  decide +kernel

end Crypto.Kzg.FrAdd.X86_64
