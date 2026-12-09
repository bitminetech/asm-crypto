import Models.BlsFpMulStandardImage
import Proofs.KzgFrMul.X86Code
import Proofs.BlsFpMul.X86StandardReturn

namespace Crypto.BlsFpMul.X86_64.ADX

open X86
open Crypto.X86_64 (ByteReader byte fields)

/-- Decode the exact BMI2 and ADX encodings emitted by the staged body. -/
private def extension (bytes : Array UInt8) : ByteReader Op := do
  let pfx ← byte bytes
  if pfx = 0xc4 then
    guard ((← byte bytes) = 0xe2)
    guard ((← byte bytes) = 0xfb)
    guard ((← byte bytes) = 0xf6)
    let form ← fields bytes 0
    return .mulx .q form.r .rax form.rm
  else
    guard (pfx = 0x66 ∨ pfx = 0xf3)
    guard ((← byte bytes) = 0x4c)
    guard ((← byte bytes) = 0x0f)
    guard ((← byte bytes) = 0x38)
    guard ((← byte bytes) = 0xf6)
    let form ← fields bytes 12
    return .adx (pfx = 0xf3) .q form.r form.rm

def decodeChunk (bytes : Array UInt8) : Option Instr := do
  if let some i := Crypto.Kzg.FrMul.X86_64.decodeChunk bytes then return i
  let (op, width) ← (extension bytes).run 0
  return ⟨op, width⟩

def checkedChunk (bytes : Array UInt8) : Bool := (decodeChunk bytes).any fun i => i.len == bytes.size

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
theorem decoded_widths : Standard.x86ADXInstructions.all checkedChunk = true := by decide +kernel

open Crypto.BlsFpMul.X86_64 (mov correctionLast selectCode stores)
open Crypto.Poly1305.X86_64 (loadWord)
open Crypto.Kzg.FrMul.X86_64 (clear)
open Crypto.ChaCha20.X86_64 (fromReg relative)

def mulSource (off width : Nat) : Instr := ⟨.mulx .q .rbp .rax (.mem (fromReg .rsi off)), width⟩
def mulPool (start next off : Nat) : Instr :=
  ⟨.mulx .q .rbp .rax (.mem (relative (BitVec.ofNat 64 (Standard.x86ADXModulusOffset + off - (start + next))))), 9⟩
def carry (overflow : Bool) (dst src : GPR) : Instr := ⟨.adx overflow .q dst (.reg src), 6⟩
def finishCarries : List Instr :=
  [⟨.mov .d (.reg .rax) (.imm 0), 5⟩, carry false .r14 .rax, carry true .r15 .rax, carry false .r15 .rax]
def column (source : Instr) (lo hi : GPR) : List Instr :=
  [source, carry false lo .rax, carry true hi .rbp]
def productBody : List Instr :=
  column (mulSource 0 5) .r8 .r9 ++ column (mulSource 8 6) .r9 .r10 ++
  column (mulSource 16 6) .r10 .r11 ++ column (mulSource 24 6) .r11 .r12 ++
  column (mulSource 32 6) .r12 .r13 ++ column (mulSource 40 6) .r13 .r14 ++ finishCarries

def correctionBody (start width : Nat) : List Instr :=
  [mov .rdx .r8,
   ⟨.imulr .q .rdx (.mem (relative (BitVec.ofNat 64 (Standard.x86ADXModulusOffset + 48 - (start + 144 + width))))) none, 8⟩,
   StandardCall.clearStatus] ++
  column (mulPool start (155 + width) 0) .r8 .r9 ++
  column (mulPool start (176 + width) 8) .r9 .r10 ++
  column (mulPool start (197 + width) 16) .r10 .r11 ++
  column (mulPool start (218 + width) 24) .r11 .r12 ++
  column (mulPool start (239 + width) 32) .r12 .r13 ++
  column (mulPool start (260 + width) 40) .r13 .r14 ++ finishCarries ++
  [mov .r8 .r9, mov .r9 .r10, mov .r10 .r11, mov .r11 .r12,
   mov .r12 .r13, mov .r13 .r14, mov .r14 .r15]

def round (off width start : Nat) : List Instr :=
  [loadWord .rdx .rbx off width, clear .r15] ++ productBody ++ correctionBody start width

def subPool (op : BinKind) (dst : GPR) (next off : Nat) : Instr :=
  ⟨.bin op .q (.reg dst) (.mem (relative (BitVec.ofNat 64 (Standard.x86ADXModulusOffset + off - (1967 + next))))), 7⟩

def compareCode : List Instr :=
  [mov .rax .r8, subPool .sub .rax 10 0, mov .rcx .r9, subPool .sbb .rcx 20 8,
   mov .rdx .r10, subPool .sbb .rdx 30 16, mov .rsi .r11, subPool .sbb .rsi 40 24,
   mov .rbx .r12, subPool .sbb .rbx 50 32, mov .rbp .r13, subPool .sbb .rbp 60 40,
   ⟨.bin .sbb .q (.reg .r14) (.imm 0), 4⟩]

def stagedCode : List Instr :=
  StandardCall.entry ++ round 0 3 48 ++ round 8 4 367 ++ round 16 4 687 ++
  round 24 4 1007 ++ round 32 4 1327 ++ round 40 4 1647 ++ compareCode ++ selectCode ++ stores ++ StandardCall.leave

set_option maxRecDepth 32768 in
set_option maxHeartbeats 15000000 in
theorem exact : Standard.x86ADXInstructions.mapM decodeChunk = some stagedCode := by decide +kernel

end Crypto.BlsFpMul.X86_64.ADX
