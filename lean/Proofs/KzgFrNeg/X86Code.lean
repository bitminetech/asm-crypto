import Models.KzgFrNegImage
import Proofs.X25519Add.Decode
import Proofs.Poly1305.X86MacFragments
import Proofs.Poly1305.X86AeadCode

namespace Crypto.KzgFrNeg.X86_64

open X86
open Crypto.X86_64 (ByteReader byte fields)
open Crypto.ChaCha20.X86_64 (fromReg returnInstr)
open Crypto.Poly1305.X86_64 (loadWord saveWord)

private def extra (bytes : Array UInt8) : ByteReader Op := do
  let rex ← byte bytes
  guard (0x48 ≤ rex ∧ rex ≤ 0x4f)
  let opcode ← byte bytes
  let form ← fields bytes (rex - 0x40)
  match opcode with
  | 0x0b => return .bin .or .q (.reg form.r) form.rm
  | 0x2b => return .bin .sub .q (.reg form.r) form.rm
  | 0x1b => return .bin .sbb .q (.reg form.r) form.rm
  | 0xf7 =>
    guard (form.ext = 3)
    return .un .neg .q form.rm
  | _ => failure

def decodeChunk (bytes : Array UInt8) : Option Instr := do
  if bytes = #[0x31, 0xc0] then return ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩
  if let some decoded := Crypto.X25519.Add.X86_64.decodeChunk bytes then return decoded
  let (op, width) ← (extra bytes).run 0
  return ⟨op, width⟩

def orWord (offset : Val) : Instr := ⟨.bin .or .q (.reg .rax) (.mem (fromReg .rdi offset)), 4⟩

def testZero : List Instr :=
  [loadWord .rax .rdi 0 3, orWord 8, orWord 16, orWord 24,
   ⟨.un .neg .q (.reg .rax), 3⟩, ⟨.bin .sbb .q (.reg .rdx) (.reg .rdx), 3⟩]

def copyConstant (dst : GPR) (i : Nat) : Instr :=
  ⟨.mov .q (.reg dst) (.mem { ripRel := true, disp := BitVec.ofNat 64 (x86ModulusOffset + i - 28) }), 7⟩

def loadConstants : List Instr :=
  [copyConstant .rax 0, copyConstant .rcx 1, copyConstant .r8 2,
   copyConstant .r9 3]

def difference : List Instr :=
  [⟨.bin .sub .q (.reg .rax) (.mem (fromReg .rdi 0)), 3⟩,
   ⟨.bin .sbb .q (.reg .rcx) (.mem (fromReg .rdi 8)), 4⟩,
   ⟨.bin .sbb .q (.reg .r8) (.mem (fromReg .rdi 16)), 4⟩,
   ⟨.bin .sbb .q (.reg .r9) (.mem (fromReg .rdi 24)), 4⟩]

def mask : List Instr :=
  [.rax, .rcx, .r8, .r9].map fun r => ⟨.bin .and .q (.reg r) (.reg .rdx), 3⟩

def stores : List Instr :=
  [saveWord .rsi 0 .rax 3, saveWord .rsi 8 .rcx 4, saveWord .rsi 16 .r8 4,
   saveWord .rsi 24 .r9 4]

def clearStatus : Instr := ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩

def program : List Instr := testZero ++ loadConstants ++ difference ++ mask ++ stores ++ [clearStatus, returnInstr]

set_option maxRecDepth 8192 in
theorem exact_program : x86Instructions.mapM decodeChunk = some program := by decide +kernel

end Crypto.KzgFrNeg.X86_64
