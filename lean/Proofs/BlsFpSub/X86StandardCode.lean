import Models.BlsFpSubStandardImage
import Proofs.KzgFrSub.X86Code
import Proofs.BlsFpNeg.X86Code
import Proofs.BlsFpSub.X86Code

namespace Crypto.BlsFpSub.X86_64.Standard

open X86
open Crypto.ChaCha20.X86_64 (fromReg relative returnInstr)
open Crypto.Poly1305.X86_64 (loadWord saveWord)

def decodeChunk (bytes : Array UInt8) : Option Instr :=
  (Crypto.Kzg.FrSub.X86_64.decodeChunk bytes).orElse (fun _ => Crypto.BlsFpNeg.X86_64.decodeChunk bytes)

abbrev inputs := Crypto.BlsFpSub.X86_64.inputs
abbrev differences := Crypto.BlsFpSub.X86_64.differences

def x86ModulusOffset : Nat := 188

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

def zeroStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
def code : List Instr := body ++ [zeroStatus, returnInstr]
def decode := decodeChunk
set_option maxRecDepth 8192 in
theorem exact_body : ((Crypto.BlsFpSub.StandardImage.x86Instructions.drop 4).take body.length).mapM decode = some body := by decide +kernel
end Crypto.BlsFpSub.X86_64.Standard
