import Models.KzgFrSubImage
import Proofs.ModularAdd.X86Code
import Proofs.Poly1305.X86AeadCode

namespace Crypto.Kzg.FrSub.X86_64

open X86
open Crypto.X86_64 (ByteReader byte fields)
open Crypto.ChaCha20.X86_64 (fromReg relative returnInstr)
open Crypto.Poly1305.X86_64 (loadWord saveWord)

private def extra (bytes : Array UInt8) : ByteReader Op := do
  let rex ← byte bytes
  guard (0x48 ≤ rex ∧ rex ≤ 0x4f)
  let opcode ← byte bytes
  let form ← fields bytes (rex - 0x40)
  match opcode with
  | 0x21 => return .bin .and .q form.rm (.reg form.r)
  | 0x23 => return .bin .and .q (.reg form.r) form.rm
  | 0x01 => return .bin .add .q form.rm (.reg form.r)
  | 0x11 => return .bin .adc .q form.rm (.reg form.r)
  | _ => failure

def clearStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩

def decodeChunk (bytes : Array UInt8) : Option Instr := do
  if let some decoded := Crypto.P256.ModAdd.X86_64.decodeChunk bytes then return decoded
  if bytes = #[0x31, 0xc0] then return clearStatus
  let (op, width) ← (extra bytes).run 0
  return ⟨op, width⟩

def loadInputs : List Instr :=
  [loadWord .rax .rdi 0 3, loadWord .rcx .rdi 8 4, loadWord .r8 .rdi 16 4, loadWord .r9 .rdi 24 4]

def difference : List Instr := loadInputs ++
  [⟨.bin .sub .q (.reg .rax) (.mem (fromReg .rsi 0)), 3⟩,
   ⟨.bin .sbb .q (.reg .rcx) (.mem (fromReg .rsi 8)), 4⟩,
   ⟨.bin .sbb .q (.reg .r8) (.mem (fromReg .rsi 16)), 4⟩,
   ⟨.bin .sbb .q (.reg .r9) (.mem (fromReg .rsi 24)), 4⟩,
   ⟨.bin .sbb .q (.reg .rsi) (.reg .rsi), 3⟩]

def constants : List Instr :=
  [⟨.mov .q (.reg .rdi) (.mem (relative (BitVec.ofNat 64 (x86ModulusOffset - 40)))), 7⟩,
   ⟨.mov .q (.reg .r10) (.mem (relative (BitVec.ofNat 64 (x86ModulusOffset + 8 - 47)))), 7⟩,
   ⟨.mov .q (.reg .r11) (.mem (relative (BitVec.ofNat 64 (x86ModulusOffset + 16 - 54)))), 7⟩,
   ⟨.bin .and .q (.reg .rdi) (.reg .rsi), 3⟩,
   ⟨.bin .and .q (.reg .r10) (.reg .rsi), 3⟩,
   ⟨.bin .and .q (.reg .r11) (.reg .rsi), 3⟩,
   ⟨.bin .and .q (.reg .rsi) (.mem (relative (BitVec.ofNat 64 (x86ModulusOffset + 24 - 70)))), 7⟩]

def correction : List Instr :=
  [⟨.bin .add .q (.reg .rax) (.reg .rdi), 3⟩,
   ⟨.bin .adc .q (.reg .rcx) (.reg .r10), 3⟩,
   ⟨.bin .adc .q (.reg .r8) (.reg .r11), 3⟩,
   ⟨.bin .adc .q (.reg .r9) (.reg .rsi), 3⟩]

def stores : List Instr :=
  [saveWord .rdx 0 .rax 3, saveWord .rdx 8 .rcx 4,
   saveWord .rdx 16 .r8 4, saveWord .rdx 24 .r9 4]

def program : List Instr := difference ++ constants ++ correction ++ stores ++ [clearStatus, returnInstr]

set_option maxRecDepth 8192 in
theorem exact_program : x86Instructions.mapM decodeChunk = some program := by
  decide +kernel

end Crypto.Kzg.FrSub.X86_64
