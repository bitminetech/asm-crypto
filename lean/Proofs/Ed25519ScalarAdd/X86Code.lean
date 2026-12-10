import Models.Ed25519ScalarAddImage
import Proofs.ModularAdd.X86Decode
import Proofs.Poly1305.X86Emit

namespace Crypto.Ed25519.ScalarAdd.X86_64

open Crypto.P256.ModAdd Crypto.P256.ModAdd.X86_64
open X86
open Crypto.ChaCha20.X86_64 (execute fromReg returnInstr)

def atReg (r : GPR) (off : Val) : Operand := .mem (fromReg r off)

def loadsAdd : List Instr :=
  [⟨.mov .q (.reg .r8) (atReg .rdi 0#64), 3⟩,
   ⟨.mov .q (.reg .r9) (atReg .rdi 8#64), 4⟩,
   ⟨.mov .q (.reg .r10) (atReg .rdi 16#64), 4⟩,
   ⟨.mov .q (.reg .r11) (atReg .rdi 24#64), 4⟩,
   ⟨.bin .add .q (.reg .r8) (atReg .rsi 0#64), 3⟩,
   ⟨.bin .adc .q (.reg .r9) (atReg .rsi 8#64), 4⟩,
   ⟨.bin .adc .q (.reg .r10) (atReg .rsi 16#64), 4⟩,
   ⟨.bin .adc .q (.reg .r11) (atReg .rsi 24#64), 4⟩,
   ⟨.mov .d (.reg .rax) (.imm 0#64), 5⟩,
   ⟨.bin .adc .q (.reg .rax) (.imm 0#64), 4⟩]

def saveResult : List Instr :=
  [⟨.mov .q (atReg .rcx 0#64) (.reg .r8), 3⟩,
   ⟨.mov .q (atReg .rcx 8#64) (.reg .r9), 4⟩,
   ⟨.mov .q (atReg .rcx 16#64) (.reg .r10), 4⟩,
   ⟨.mov .q (atReg .rcx 24#64) (.reg .r11), 4⟩]

def subtractModulus : List Instr :=
  [⟨.bin .sub .q (.reg .r8) (atReg .rdx 0#64), 3⟩,
   ⟨.bin .sbb .q (.reg .r9) (atReg .rdx 8#64), 4⟩,
   ⟨.bin .sbb .q (.reg .r10) (atReg .rdx 16#64), 4⟩,
   ⟨.bin .sbb .q (.reg .r11) (atReg .rdx 24#64), 4⟩,
   ⟨.bin .sbb .q (.reg .rax) (.imm 0#64), 4⟩]

def selectResult : List Instr :=
  [⟨.cmov .b .q .r8 (atReg .rcx 0#64), 4⟩,
   ⟨.cmov .b .q .r9 (atReg .rcx 8#64), 5⟩,
   ⟨.cmov .b .q .r10 (atReg .rcx 16#64), 5⟩,
   ⟨.cmov .b .q .r11 (atReg .rcx 24#64), 5⟩]

def code : List Instr :=
  loadsAdd ++ saveResult ++ subtractModulus ++ selectResult ++ saveResult ++ [⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩, returnInstr]

set_option maxRecDepth 8192 in
theorem code_exact : instructions.mapM decodeChunk = some code := by decide +kernel

end Crypto.Ed25519.ScalarAdd.X86_64
