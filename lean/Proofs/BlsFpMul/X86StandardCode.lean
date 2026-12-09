import Models.BlsFpMulStandardImage
import Proofs.BlsFpMul.X86Code

namespace Crypto.BlsFpMul.X86_64.StandardCall

open X86
open Crypto.BlsFpMul.X86_64
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.X86_64 (loadWord)
open Crypto.ChaCha20.X86_64 (relative returnInstr fromReg)
open Crypto.Kzg.FrMul.X86_64 (clear firstLimb correctionLimb decodeChunk checkedChunk)

def entry : List Instr :=
  (stackSlots.take 6).map (fun (r, bytes) => ⟨.push .q (.reg r), bytes⟩) ++
  [⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩,
   ⟨.mov .q (.mem (fromReg .rsp 0)) (.reg .rdx), 4⟩,
   mov .rdx .rsi, mov .rsi .rdi, mov .rbx .rdx,
   clear .r8, clear .r9, clear .r10, clear .r11, clear .r12, clear .r13, clear .r14]

def ripOperand (start next pool : Nat) : Operand :=
  .mem (relative (BitVec.ofNat 64 (Standard.x86ModulusOffset + pool - (start + next))))

def factor (start : Nat) : List Instr :=
  [mov .rcx .r8, ⟨.imulr .q .rcx (ripOperand start 11 48) none, 8⟩]

def readPool (start next pool : Nat) : Instr :=
  ⟨.mov .q (.reg .rax) (ripOperand start next pool), 7⟩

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
  ⟨.bin op .q (.reg dst) (ripOperand 2075 next pool), 7⟩

def compareCode : List Instr :=
  [mov .rax .r8, subPool .sub .rax 10 0, mov .rcx .r9, subPool .sbb .rcx 20 8,
   mov .rdx .r10, subPool .sbb .rdx 30 16, mov .rsi .r11, subPool .sbb .rsi 40 24,
   mov .rbx .r12, subPool .sbb .rbx 50 32, mov .rbp .r13, subPool .sbb .rbp 60 40,
   ⟨.bin .sbb .q (.reg .r14) (.imm 0), 4⟩]

def leave : List Instr := [⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩, ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩] ++
  (stackSlots.take 6).reverse.map (fun (r, bytes) => ⟨.pop .q (.reg r), bytes⟩) ++ [returnInstr]

def stagedCode : List Instr :=
  entry ++ round 0 3 48 ++ round 8 4 385 ++ round 16 4 723 ++
  round 24 4 1061 ++ round 32 4 1399 ++ round 40 4 1737 ++ compareCode ++ selectCode ++ stores ++ leave

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
theorem exact : Standard.x86Instructions.mapM decodeChunk = some stagedCode := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
theorem decoded_widths : Standard.x86Instructions.all checkedChunk = true := by decide +kernel

end Crypto.BlsFpMul.X86_64.StandardCall
