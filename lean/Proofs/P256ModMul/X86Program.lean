import Proofs.P256ModMul.X86Code
import Proofs.KzgFrMul.X86Access

namespace Crypto.P256.ModMul.X86_64

open X86
open Crypto.X86_64 (mulOperand)
open Crypto.Kzg.FrMul.X86_64 (clear pushInstruction decodeChunk)
open Crypto.Poly1305.X86_64 (loadWord saveWord move)
open Crypto.ChaCha20.X86_64 (fromReg)
open Crypto.HMACSHA256.X86_64 (saveSlots returnSlots popInstruction)

def add (dst src : GPR) : Instr := ⟨.bin .add .q (.reg dst) (.reg src), 3⟩
def adc (dst : GPR) : Instr := ⟨.bin .adc .q (.reg dst) (.imm 0), 4⟩

def entry : List Instr :=
  saveSlots.map pushInstruction ++ [move .rbx .rdx] ++ ([.r8, .r9, .r10, .r11, .r12] : List GPR).map clear

def multiplyDigit (digit : GPR) : Instr := mulOperand (.reg digit) 3

def firstLimb (digit : GPR) : List Instr :=
  [multiplyDigit digit, add .r8 .rax, adc .rdx, move .rbp .rdx]

def middleLimb (digit acc : GPR) : List Instr :=
  [multiplyDigit digit, add .rax .rbp, adc .rdx, add acc .rax, adc .rdx, move .rbp .rdx]

def lastLimb (digit : GPR) : List Instr :=
  [multiplyDigit digit, add .rax .rbp, adc .rdx, add .r11 .rax, adc .rdx, add .r12 .rdx, adc .r13]

def mac (source digit : GPR) : List Instr :=
  [loadWord .rax source 0 3] ++ firstLimb digit ++
    [loadWord .rax source 8 4] ++ middleLimb digit .r9 ++
    [loadWord .rax source 16 4] ++ middleLimb digit .r10 ++
    [loadWord .rax source 24 4] ++ lastLimb digit

def digitPrefix (offset : Val) (width : Nat) : List Instr :=
  [clear .r13, loadWord .r14 .rbx offset width]

def factor : List Instr :=
  [move .r15 .r8, ⟨.imulr .q .r15 (.mem (fromReg .rcx 32)) none, 5⟩]

def shiftLimb : List Instr :=
  [move .r8 .r9, move .r9 .r10, move .r10 .r11, move .r11 .r12, move .r12 .r13]

def round (offset : Val) (width : Nat) : List Instr :=
  digitPrefix offset width ++ mac .rsi .r14 ++ factor ++ mac .rcx .r15 ++ shiftLimb

def subtract : List Instr :=
  [move .rax .r8, ⟨.bin .sub .q (.reg .rax) (.mem (fromReg .rcx 0)), 3⟩,
   move .rdx .r9, ⟨.bin .sbb .q (.reg .rdx) (.mem (fromReg .rcx 8)), 4⟩,
   move .r14 .r10, ⟨.bin .sbb .q (.reg .r14) (.mem (fromReg .rcx 16)), 4⟩,
   move .r15 .r11, ⟨.bin .sbb .q (.reg .r15) (.mem (fromReg .rcx 24)), 4⟩,
   ⟨.bin .sbb .q (.reg .r12) (.imm 0), 4⟩]

def select : List Instr :=
  [⟨.cmov .ae .q .r8 (.reg .rax), 4⟩, ⟨.cmov .ae .q .r9 (.reg .rdx), 4⟩,
   ⟨.cmov .ae .q .r10 (.reg .r14), 4⟩, ⟨.cmov .ae .q .r11 (.reg .r15), 4⟩]

def stores : List Instr :=
  [saveWord .rdi 0 .r8 3, saveWord .rdi 8 .r9 4, saveWord .rdi 16 .r10 4, saveWord .rdi 24 .r11 4]

def exit : List Instr := subtract ++ select ++ stores ++ returnSlots.map popInstruction ++ [⟨.ret, 1⟩]

def code : List Instr := entry ++ round 0 3 ++ round 8 4 ++ round 16 4 ++ round 24 4 ++ exit

set_option maxRecDepth 32768 in
set_option maxHeartbeats 12000000 in
theorem exact : instructions.mapM decodeChunk = some code := by decide +kernel

end Crypto.P256.ModMul.X86_64
