import Models.Ed25519FreezeImage
import Proofs.X25519Add.X86Arithmetic

namespace Crypto.Ed25519.Freeze.X86_64

open X86
open Crypto.X86_64 (ByteReader byte fields immediate)

private def decodeExtra (bytes : Array UInt8) : ByteReader Op := do
  let first ← byte bytes
  guard (0x48 ≤ first ∧ first ≤ 0x4f)
  let opcode ← byte bytes
  if opcode = 0x6b then
    let field ← fields bytes (first - 0x40)
    return .imulr .q field.r field.rm (some (← immediate bytes 1))
  else
    guard (opcode = 0x0f)
    guard ((← byte bytes) = 0xba)
    let field ← fields bytes (first - 0x40)
    guard (field.ext = 6)
    let .reg dst := field.rm | failure
    return .bit .btr .q (.reg dst) (.imm (BitVec.ofNat 64 (← byte bytes)))

def decodeChunk (bytes : Array UInt8) : Option Instr := do
  if let some insn := Crypto.AES128CTR.X86_64.decodeChunk bytes then return insn
  let (op, size) ← (decodeExtra bytes).run 0
  return ⟨op, size⟩


open Crypto.ChaCha20.X86_64 (returnInstr)

open Crypto.Poly1305.X86_64 (loadWord saveWord)

def loads : List Instr :=
  [loadWord .r8 .rdi 0 3, loadWord .r9 .rdi 8 4, loadWord .r10 .rdi 16 4, loadWord .r11 .rdi 24 4]

def stores : List Instr :=
  [saveWord .rsi 0 .r8 3, saveWord .rsi 8 .r9 4, saveWord .rsi 16 .r10 4, saveWord .rsi 24 .r11 4]

def zeroStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩


def copy (dst src : GPR) : Instr := ⟨.mov .q (.reg dst) (.reg src), 3⟩
def shr63 (dst : GPR) : Instr := ⟨.shift .shr .q (.reg dst) (.imm8 63), 4⟩
def btr63 (dst : GPR) : Instr := ⟨.bit .btr .q (.reg dst) (.imm 63), 5⟩
def adcZero (dst : GPR) : Instr := ⟨.bin .adc .q (.reg dst) (.imm 0), 4⟩

def fold : List Instr :=
  [copy .rax .r11, shr63 .rax, btr63 .r11, ⟨.imulr .q .rax (.reg .rax) (some 19), 4⟩,
   ⟨.bin .add .q (.reg .r8) (.reg .rax), 3⟩, adcZero .r9, adcZero .r10, adcZero .r11]

def addOffset : List Instr :=
  [copy .rax .r8, copy .rcx .r9, copy .rdx .r10, copy .rdi .r11,
   ⟨.bin .add .q (.reg .rax) (.imm 19), 4⟩, adcZero .rcx, adcZero .rdx, adcZero .rdi]

def select : List Instr :=
  [btr63 .rdi, ⟨.cmov .b .q .r8 (.reg .rax), 4⟩, ⟨.cmov .b .q .r9 (.reg .rcx), 4⟩,
   ⟨.cmov .b .q .r10 (.reg .rdx), 4⟩, ⟨.cmov .b .q .r11 (.reg .rdi), 4⟩]

def program : List Instr := loads ++ fold ++ fold ++ addOffset ++ select ++ stores ++ [zeroStatus, returnInstr]

set_option maxRecDepth 8192 in
theorem exact_program : x86Instructions.mapM decodeChunk = some program := by decide +kernel

end Crypto.Ed25519.Freeze.X86_64
