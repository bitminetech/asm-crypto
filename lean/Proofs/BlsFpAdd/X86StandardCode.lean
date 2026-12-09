import Models.BlsFpAddStandardImage
import Proofs.BlsFpSub.X86Code

namespace Crypto.BlsFpAdd.X86_64.Standard

open X86
open Crypto.ChaCha20.X86_64 (fromReg relative returnInstr)
open Crypto.Poly1305.X86_64 (saveWord)
open Crypto.X86_64 (ByteReader byte fields immediate)
open Crypto.BlsFpSub.X86_64 (inputs)

def x86ModulusOffset : Nat := Crypto.BlsFpAdd.StandardImage.x86ModulusOffset - 12

private def decodeArithmetic (bytes : Array UInt8) : ByteReader Op := do
  let rex ← byte bytes
  guard (0x48 ≤ rex ∧ rex ≤ 0x4f)
  let op ← byte bytes
  if op = 0x0f then
    guard ((← byte bytes) = 0x42)
    let operands ← fields bytes (rex - 0x40)
    return .cmov .b .q operands.r operands.rm
  let operands ← fields bytes (rex - 0x40)
  match op with
  | 0x03 => return .bin .add .q (.reg operands.r) operands.rm
  | 0x13 => return .bin .adc .q (.reg operands.r) operands.rm
  | 0x2b => return .bin .sub .q (.reg operands.r) operands.rm
  | 0x1b => return .bin .sbb .q (.reg operands.r) operands.rm
  | 0x19 => return .bin .sbb .q operands.rm (.reg operands.r)
  | 0x83 =>
    guard (operands.ext = 3)
    return .bin .sbb .q operands.rm (.imm (← immediate bytes 1))
  | _ => failure

def decode (bytes : Array UInt8) : Option Instr :=
  (do let (op, width) ← (decodeArithmetic bytes).run 0; some (⟨op, width⟩ : Instr)).orElse
    (fun _ => Crypto.BlsFpSub.X86_64.decodeChunk bytes)

def additions : List Instr :=
  [⟨.bin .add .q (.reg .rax) (.mem (fromReg .rdx 0)), 3⟩,
   ⟨.bin .adc .q (.reg .rcx) (.mem (fromReg .rdx 8)), 4⟩,
   ⟨.bin .adc .q (.reg .r8) (.mem (fromReg .rdx 16)), 4⟩,
   ⟨.bin .adc .q (.reg .r9) (.mem (fromReg .rdx 24)), 4⟩,
   ⟨.bin .adc .q (.reg .r10) (.mem (fromReg .rdx 32)), 4⟩,
   ⟨.bin .adc .q (.reg .r11) (.mem (fromReg .rdx 40)), 4⟩,
   ⟨.bin .sbb .q (.reg .rsi) (.reg .rsi), 3⟩]

def stores : List Instr :=
  [saveWord .rdi 0 .rax 3, saveWord .rdi 8 .rcx 4, saveWord .rdi 16 .r8 4,
   saveWord .rdi 24 .r9 4, saveWord .rdi 32 .r10 4, saveWord .rdi 40 .r11 4]

def modulusAt (limb after : Nat) : Operand :=
  .mem (relative (BitVec.ofNat 64 (x86ModulusOffset + limb - after)))

def reduce : List Instr :=
  [⟨.bin .sub .q (.reg .rax) (modulusAt 0 79), 7⟩,
   ⟨.bin .sbb .q (.reg .rcx) (modulusAt 8 86), 7⟩,
   ⟨.bin .sbb .q (.reg .r8) (modulusAt 16 93), 7⟩,
   ⟨.bin .sbb .q (.reg .r9) (modulusAt 24 100), 7⟩,
   ⟨.bin .sbb .q (.reg .r10) (modulusAt 32 107), 7⟩,
   ⟨.bin .sbb .q (.reg .r11) (modulusAt 40 114), 7⟩,
   ⟨.bin .sbb .q (.reg .rsi) (.imm 0), 4⟩]

def select : List Instr :=
  [⟨.cmov .b .q .rax (.mem (fromReg .rdi 0)), 4⟩,
   ⟨.cmov .b .q .rcx (.mem (fromReg .rdi 8)), 5⟩,
   ⟨.cmov .b .q .r8 (.mem (fromReg .rdi 16)), 5⟩,
   ⟨.cmov .b .q .r9 (.mem (fromReg .rdi 24)), 5⟩,
   ⟨.cmov .b .q .r10 (.mem (fromReg .rdi 32)), 5⟩,
   ⟨.cmov .b .q .r11 (.mem (fromReg .rdi 40)), 5⟩]

def body : List Instr := inputs ++ additions ++ stores ++ reduce ++ select ++ stores

def zeroStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩

def code : List Instr := body ++ [zeroStatus, returnInstr]

abbrev program := code

theorem exact_body : ((Crypto.BlsFpAdd.StandardImage.x86Instructions.drop 4).take body.length).mapM decode = some body := by decide +kernel

end Crypto.BlsFpAdd.X86_64.Standard
