import Models.X25519MulStandardImage
import Proofs.X25519MulA24.X86Program

namespace Crypto.X25519.Mul.Standard.X86_64


open X86
open Crypto.ChaCha20.X86_64 (fromReg returnInstr)
open Crypto.Poly1305.X86_64 (loadWord saveWord)
open Crypto.X25519.MulA24.X86_64 (decodeChunk mov add adcHigh multiplyTop)
open Crypto.X25519.Add.X86_64 (captureCarry restrictCarry foldLow)

def zeroRegister (reg : GPR) : Instr := ⟨.bin .xor .d (.reg reg) (.reg reg), 3⟩

def entry : List Instr :=
  [⟨.bin .sub .q (.reg .rsp) (.imm 72), 4⟩, mov .rcx .rdi, mov .rdi .rdx,
   zeroRegister .r8, zeroRegister .r9, zeroRegister .r10]

def memoryMultiply (i : Nat) : Instr :=
  ⟨.muldiv .mul .q (.mem (fromReg .rcx (BitVec.ofNat 64 (i * 8)))), if i = 0 then 3 else 4⟩

def adcRegister (d s : GPR) : Instr := ⟨.bin .adc .q (.reg d) (.reg s), 3⟩

def adcZero (d : GPR) : Instr := ⟨.bin .adc .q (.reg d) (.imm 0), 4⟩

def multiplyAccumulate (i j : Nat) : List Instr :=
  [loadWord .rax .rsi (BitVec.ofNat 64 (i * 8)) (if i = 0 then 3 else 4),
   memoryMultiply j, add .r8 .rax, adcRegister .r9 .rdx, adcZero .r10]

def emitColumn (k : Nat) : List Instr :=
  [saveWord .rsp (BitVec.ofNat 64 (k * 8)) .r8 (if k = 0 then 4 else 5),
   mov .r8 .r9, mov .r9 .r10, zeroRegister .r10]

def column (k : Nat) (products : List (Nat × Nat)) : List Instr :=
  products.flatMap (fun (i,j) => multiplyAccumulate i j) ++ emitColumn k

def product : List Instr :=
  column 0 [(0,0)] ++ column 1 [(0,1),(1,0)] ++ column 2 [(0,2),(1,1),(2,0)] ++
    column 3 [(0,3),(1,2),(2,1),(3,0)] ++ column 4 [(1,3),(2,2),(3,1)] ++ column 5 [(2,3),(3,2)] ++
    multiplyAccumulate 3 3 ++ [saveWord .rsp 48 .r8 5, saveWord .rsp 56 .r9 5]

def regMultiply : Instr := ⟨.muldiv .mul .q (.reg .r11), 3⟩

def middlePartial (carry target next : GPR) (off : Val) : List Instr :=
  [loadWord .rax .rsp off 5, regMultiply, add .rax carry, adcHigh, mov target .rax, mov next .rdx]

def scaledHigh : List Instr :=
  [⟨.mov .d (.reg .r11) (.imm 38), 6⟩, loadWord .rax .rsp 32 5, regMultiply, mov .r8 .rax, mov .r9 .rdx] ++
  middlePartial .r9 .r9 .r10 40 ++ middlePartial .r10 .r10 .rcx 48 ++
  [loadWord .rax .rsp 56 5, regMultiply, add .rax .rcx, adcHigh, mov .rcx .rax]

def addLow : List Instr :=
  [⟨.bin .add .q (.reg .r8) (.mem (fromReg .rsp 0)), 4⟩,
   ⟨.bin .adc .q (.reg .r9) (.mem (fromReg .rsp 8)), 5⟩,
   ⟨.bin .adc .q (.reg .r10) (.mem (fromReg .rsp 16)), 5⟩,
   ⟨.bin .adc .q (.reg .rcx) (.mem (fromReg .rsp 24)), 5⟩, adcHigh]

def foldTop : List Instr := [multiplyTop, foldLow, adcZero .r9, adcZero .r10, adcZero .rcx]

def foldLast : List Instr := [captureCarry, restrictCarry, foldLow]

def stores : List Instr :=
  [saveWord .rdi 0 .r8 3, saveWord .rdi 8 .r9 4, saveWord .rdi 16 .r10 4, saveWord .rdi 24 .rcx 4]

def returnOK : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩

def exit : List Instr := [⟨.bin .add .q (.reg .rsp) (.imm 72), 4⟩, returnOK, returnInstr]

def program : List Instr :=
  entry ++ product ++ scaledHigh ++ addLow ++ foldTop ++ foldLast ++ stores ++ exit

set_option maxRecDepth 16384 in
theorem exact_program : instructions.mapM decodeChunk = some program := by decide +kernel

end Crypto.X25519.Mul.Standard.X86_64
