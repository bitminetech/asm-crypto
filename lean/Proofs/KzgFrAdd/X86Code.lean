import Models.KzgFrAddImage
import Proofs.KzgFrSub.X86Code

namespace Crypto.Kzg.FrAdd.X86_64

open X86
open Crypto.Poly1305.X86_64 (loadWord saveWord)
open Crypto.ChaCha20.X86_64 (fromReg relative returnInstr)

def loadInputs : List Instr :=
  [loadWord .rax .rdi 0 3, loadWord .rcx .rdi 8 4, loadWord .r8 .rdi 16 4, loadWord .r9 .rdi 24 4]

def stores : List Instr :=
  [saveWord .rdx 0 .rax 3, saveWord .rdx 8 .rcx 4,
   saveWord .rdx 16 .r8 4, saveWord .rdx 24 .r9 4]

def sumCode : List Instr := loadInputs ++
  [⟨.bin .add .q (.reg .rax) (.mem (fromReg .rsi 0)), 3⟩,
   ⟨.bin .adc .q (.reg .rcx) (.mem (fromReg .rsi 8)), 4⟩,
   ⟨.bin .adc .q (.reg .r8) (.mem (fromReg .rsi 16)), 4⟩,
   ⟨.bin .adc .q (.reg .r9) (.mem (fromReg .rsi 24)), 4⟩]

def saveSum : List Instr :=
  [⟨.mov .q (.reg .rdi) (.reg .rax), 3⟩,
   ⟨.mov .q (.reg .rsi) (.reg .rcx), 3⟩,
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
  [⟨.cmov .b .q .rax (.reg .rdi), 4⟩,
   ⟨.cmov .b .q .rcx (.reg .rsi), 4⟩,
   ⟨.cmov .b .q .r8 (.reg .r10), 4⟩,
   ⟨.cmov .b .q .r9 (.reg .r11), 4⟩]

def clearStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  if bytes = #[0x31, 0xc0] then some clearStatus else Crypto.Kzg.FrSub.X86_64.decodeChunk bytes

def program : List Instr := sumCode ++ saveSum ++ subtractModulus ++ selectResult ++ stores ++ [clearStatus, returnInstr]

set_option maxRecDepth 8192 in
theorem exact_program : x86Instructions.mapM decodeChunk = some program := by
  decide +kernel

end Crypto.Kzg.FrAdd.X86_64
