import Models.X25519MulA24Image
import Proofs.X25519Add.X86Arithmetic

namespace Crypto.X25519.MulA24.X86_64

open X86
open Crypto.ChaCha20.X86_64 (returnInstr)
open Crypto.Poly1305.X86_64 (loadWord)
open Crypto.X25519.Add.X86_64 (stores captureCarry restrictCarry foldLow foldWords)

abbrev decodeChunk := Crypto.Poly1305.X86_64.decodeChunk

def factorMove : Instr := ⟨.mov .d (.reg .rcx) (.imm 121665), 5⟩

def umul : Instr := ⟨.muldiv .mul .q (.reg .rcx), 3⟩

def mov (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩

def add (dst src : GPR) : Instr := ⟨.bin .add .q (.reg dst) (.reg src), 3⟩

def adcHigh : Instr := ⟨.bin .adc .q (.reg .rdx) (.imm 0), 4⟩

def firstProduct : List Instr :=
  [factorMove, loadWord .rax .rsi 0 3, umul, mov .r8 .rax, mov .r9 .rdx]

def middleProduct (sum next : GPR) (off : Val) : List Instr :=
  [loadWord .rax .rsi off 4, umul, add sum .rax, adcHigh, mov next .rdx]

def highProduct : List Instr := [loadWord .rax .rsi 24 4, umul, add .r11 .rax, adcHigh]

def multiplyTop : Instr := ⟨.imulr .q .rax (.reg .rdx) (some 38#64), 4⟩

def scale : List Instr := firstProduct ++ middleProduct .r9 .r10 8 ++ middleProduct .r10 .r11 16 ++ highProduct

def program : List Instr :=
  scale ++ [multiplyTop] ++ foldWords ++ [captureCarry, restrictCarry, foldLow] ++ stores ++ [returnInstr]

set_option maxRecDepth 8192 in
theorem exact_program : instructions.mapM decodeChunk = some program := by decide +kernel

end Crypto.X25519.MulA24.X86_64
