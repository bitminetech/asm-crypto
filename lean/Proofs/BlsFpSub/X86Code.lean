import Models.BlsFpSubImage
import Proofs.KzgFrSub.X86Code
import Proofs.BlsFpNeg.X86Code

namespace Crypto.BlsFpSub.X86_64

open X86
open Crypto.ChaCha20.X86_64 (fromReg relative returnInstr)
open Crypto.Poly1305.X86_64 (loadWord saveWord)

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  (Crypto.Kzg.FrSub.X86_64.decodeChunk bytes).orElse (fun _ => Crypto.BlsFpNeg.X86_64.decodeChunk bytes)

def inputs : List Instr :=
  [loadWord .rax .rsi 0 3, loadWord .rcx .rsi 8 4, loadWord .r8 .rsi 16 4,
   loadWord .r9 .rsi 24 4, loadWord .r10 .rsi 32 4, loadWord .r11 .rsi 40 4]

def differences : List Instr :=
  [⟨.bin .sub .q (.reg .rax) (.mem (fromReg .rdx 0)), 3⟩,
   ⟨.bin .sbb .q (.reg .rcx) (.mem (fromReg .rdx 8)), 4⟩,
   ⟨.bin .sbb .q (.reg .r8) (.mem (fromReg .rdx 16)), 4⟩,
   ⟨.bin .sbb .q (.reg .r9) (.mem (fromReg .rdx 24)), 4⟩,
   ⟨.bin .sbb .q (.reg .r10) (.mem (fromReg .rdx 32)), 4⟩,
   ⟨.bin .sbb .q (.reg .r11) (.mem (fromReg .rdx 40)), 4⟩,
   ⟨.bin .sbb .q (.reg .rsi) (.reg .rsi), 3⟩]

def maskLimb (offset after : Nat) : List Instr :=
  [⟨.mov .q (.reg .rdx) (.mem (relative (BitVec.ofNat 64 (x86ModulusOffset + offset - after)))), 7⟩,
   ⟨.bin .and .q (.reg .rdx) (.reg .rsi), 3⟩]

def firstLimb : List Instr :=
  maskLimb 0 56 ++ [⟨.bin .add .q (.reg .rax) (.reg .rdx), 3⟩, saveWord .rdi 0 .rax 3]

def carryLimb (r : GPR) (offset after : Nat) : List Instr :=
  [⟨.bin .sbb .q (.reg .rax) (.reg .rax), 3⟩] ++ maskLimb offset after ++
  [⟨.un .neg .q (.reg .rax), 3⟩, ⟨.bin .adc .q (.reg r) (.reg .rdx), 3⟩,
    saveWord .rdi (BitVec.ofNat 64 offset) r 4]

def body : List Instr :=
  inputs ++ differences ++ firstLimb ++ carryLimb .rcx 8 75 ++ carryLimb .r8 16 98 ++
    carryLimb .r9 24 121 ++ carryLimb .r10 32 144 ++ carryLimb .r11 40 167

def program : List Instr := body ++ [returnInstr]

set_option maxRecDepth 8192 in
theorem exact_program : x86Instructions.mapM decodeChunk = some program := by decide +kernel

end Crypto.BlsFpSub.X86_64
