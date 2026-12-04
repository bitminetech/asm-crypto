import Models.BlsFpMulImage
import Proofs.KzgFrMul.X86Products
import Proofs.KzgFrMul.X86ABI

namespace Crypto.BlsFpMul.X86_64

open X86
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.X86_64 (loadWord)
open Crypto.ChaCha20.X86_64 (relative returnInstr fromReg)
open Crypto.Kzg.FrMul.X86_64 (clear firstLimb addLimb correctionLimb multiplyDigit
  decodeChunk checkedChunk)

def mov (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩
def add (dst src : GPR) : Instr := ⟨.bin .add .q (.reg dst) (.reg src), 3⟩
def adc (dst : GPR) : Instr := ⟨.bin .adc .q (.reg dst) (.imm 0), 4⟩

def stackSlots : List (GPR × Nat) :=
  [(.rbx, 1), (.rbp, 1), (.r12, 2), (.r13, 2), (.r14, 2), (.r15, 2), (.rdi, 1)]

def enter : List Instr :=
  stackSlots.map (fun (r, bytes) => ⟨.push .q (.reg r), bytes⟩) ++
  [mov .rbx .rdx, clear .r8, clear .r9, clear .r10, clear .r11, clear .r12, clear .r13, clear .r14]

def lastProduct : List Instr :=
  [multiplyDigit, add .rax .rbp, adc .rdx, add .r13 .rax, adc .rdx, add .r14 .rdx, adc .r15]

def product (off : Word) (width : Nat) : List Instr :=
  [clear .r15, loadWord .rcx .rbx off width, loadWord .rax .rsi 0 3] ++ firstLimb ++
  [loadWord .rax .rsi 8 4] ++ addLimb .r9 ++
  [loadWord .rax .rsi 16 4] ++ addLimb .r10 ++
  [loadWord .rax .rsi 24 4] ++ addLimb .r11 ++
  [loadWord .rax .rsi 32 4] ++ addLimb .r12 ++
  [loadWord .rax .rsi 40 4] ++ lastProduct

def ripOperand (start next pool : Nat) : Operand :=
  .mem (relative (BitVec.ofNat 64 (x86ModulusOffset + pool - (start + next))))

def factor (start : Nat) : List Instr :=
  [mov .rcx .r8, ⟨.imulr .q .rcx (ripOperand start 11 48) none, 8⟩]

def readPool (start next pool : Nat) : Instr :=
  ⟨.mov .q (.reg .rax) (ripOperand start next pool), 7⟩

def correctionLast : List Instr :=
  [multiplyDigit, add .rax .rbp, adc .rdx, add .rax .r13, adc .rdx, mov .r12 .rax,
   mov .r13 .r14, add .r13 .rdx, adc .r15, mov .r14 .r15]

def correction (start : Nat) : List Instr :=
  factor start ++ [readPool start 18 0] ++ firstLimb ++
  [readPool start 38 8] ++ correctionLimb .r9 .r8 ++
  [readPool start 68 16] ++ correctionLimb .r10 .r9 ++
  [readPool start 98 24] ++ correctionLimb .r11 .r10 ++
  [readPool start 128 32] ++ correctionLimb .r12 .r11 ++
  [readPool start 158 40] ++ correctionLast

def round (off : Word) (width start : Nat) : List Instr :=
  product off width ++ correction (start + 143 + width)

def subPool (op : BinKind) (dst : GPR) (next pool : Nat) : Instr :=
  ⟨.bin op .q (.reg dst) (ripOperand 2062 next pool), 7⟩

def select (dst src : GPR) : Instr := ⟨.cmov .ae .q dst (.reg src), 4⟩

def compareCode : List Instr :=
  [mov .rax .r8, subPool .sub .rax 10 0, mov .rcx .r9, subPool .sbb .rcx 20 8,
   mov .rdx .r10, subPool .sbb .rdx 30 16, mov .rsi .r11, subPool .sbb .rsi 40 24,
   mov .rbx .r12, subPool .sbb .rbx 50 32, mov .rbp .r13, subPool .sbb .rbp 60 40,
   ⟨.bin .sbb .q (.reg .r14) (.imm 0), 4⟩]

def selectCode : List Instr :=
  [select .r8 .rax, select .r9 .rcx, select .r10 .rdx,
   select .r11 .rsi, select .r12 .rbx, select .r13 .rbp]

def storeWord (src : GPR) (off : Word) (len : Nat) : Instr :=
  ⟨.mov .q (.mem (fromReg .rdi off)) (.reg src), len⟩

def stores : List Instr :=
  [loadWord .rdi .rsp 0 4, storeWord .r8 0 3, storeWord .r9 8 4, storeWord .r10 16 4,
   storeWord .r11 24 4, storeWord .r12 32 4, storeWord .r13 40 4]

def leave : List Instr :=
  stackSlots.reverse.map (fun (r, bytes) => ⟨.pop .q (.reg r), bytes⟩) ++ [returnInstr]

def code : List Instr :=
  enter ++ round 0 3 35 ++ round 8 4 372 ++ round 16 4 710 ++
  round 24 4 1048 ++ round 32 4 1386 ++ round 40 4 1724 ++ compareCode ++ selectCode ++ stores ++ leave

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
theorem exact : x86Instructions.mapM decodeChunk = some code := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
theorem decoded_widths : x86Instructions.all checkedChunk = true := by decide +kernel

end Crypto.BlsFpMul.X86_64
