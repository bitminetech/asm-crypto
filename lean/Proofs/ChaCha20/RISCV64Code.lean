import Models.ChaCha20Image
import Proofs.Keccak256.RISCV64Code

namespace Crypto.ChaCha20.RISCV64

open Crypto.HMACSHA256
open Crypto.RISCV64 (Addr Reg CPU Instruction)

inductive Op where
  | core (instruction : HMACSHA256.RISCV64.Op)
  | addImmediateWord (dst src : Reg) (imm : BitVec 32) (width : Nat)
  deriving DecidableEq

def xorBodyOffset : Nat := xorOffset + 10

def Op.width : Op → Nat
  | .core op => op.width
  | .addImmediateWord _ _ _ width => width

def Op.step : Op → CPU → CPU
  | .core op, cpu => op.step cpu
  | .addImmediateWord dst src imm width, cpu =>
    (cpu.advance width).put dst (((cpu.reg src).setWidth 32 + imm).signExtend 64)

private def field (word offset size : Nat) := (word >>> offset) % 2 ^ size
private def reg (n : Nat) : Reg := BitVec.ofNat 5 n

/-- Compressed word load, store, add and immediate add are decoded here.
All scalar forms already admitted by SHA/HMAC retain their decoder. -/
def decodeChunk (bytes : Array UInt8) : Option Op := do
  let r : Routine := ⟨0, bytes⟩
  let low ← r.readLittle 0 2
  if low % 4 = 2 ∧ field low 13 3 = 6 then
    let rt := reg (field low 2 5)
    let imm := BitVec.ofNat 64 (field low 7 2 * 64 + field low 9 4 * 4)
    return .core (.scalar ⟨.store .word rt 2#5 imm, 2⟩)
  if low % 4 = 0 ∧ field low 13 3 = 0 then
    let rt := reg (8 + field low 2 3)
    let imm := BitVec.ofNat 64 (field low 5 1 * 8 + field low 6 1 * 4 +
      field low 7 4 * 64 + field low 11 2 * 16)
    guard (imm ≠ 0#64)
    return .core (.scalar ⟨.addi rt 2#5 imm, 2⟩)
  if low % 4 = 0 ∧ (field low 13 3 = 2 ∨ field low 13 3 = 6) then
    let base := reg (8 + field low 7 3)
    let rt := reg (8 + field low 2 3)
    let imm := BitVec.ofNat 64 (field low 5 1 * 64 + field low 10 3 * 8 + field low 6 1 * 4)
    return .core (.scalar ⟨if field low 13 3 = 2 then .load .word rt base imm
      else .store .word rt base imm, 2⟩)
  if low % 4 = 1 ∧ field low 13 3 = 1 then
    let dst := reg (field low 7 5)
    guard (dst ≠ 0)
    let imm := BitVec.ofNat 6 (field low 12 1 * 32 + field low 2 5)
    return .addImmediateWord dst dst (imm.signExtend 32) 2
  if low % 4 = 1 ∧ field low 10 6 = 0x27 ∧ field low 5 2 = 1 then
    let dst := reg (8 + field low 7 3)
    return .core (.scalar ⟨.addw dst dst (reg (8 + field low 2 3)), 2⟩)
  return .core (← HMACSHA256.RISCV64.decodeAtBound r 0 bytes.size)

def blockCode : Option (List (Nat × Op)) :=
  Crypto.Keccak256.decodeSequence decodeChunk Op.width blockSize 0 blockInstructions

def xorCode : Option (List (Nat × Op)) :=
  Crypto.Keccak256.decodeSequence decodeChunk Op.width xorSize 0 xorInstructions

def instructionFlow (offset : Nat) (op : Op) : Option Flow := do
  let target (d : Addr) := (offset : Int) + d.toInt
  match op with
    | .core (.scalar ⟨.branch _ _ _ d, _⟩) => some (.branch (target d))
    | .core (.scalar ⟨.jump d, _⟩) => some (.jump (target d))
    | .core (.scalar ⟨.ret, _⟩) => some .ret
    | .core (.jal 1#5 d) => some (.call (target d))
    | .core (.jal ..) => none
    | _ => some .next

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
theorem block_layout : Crypto.Keccak256.leafLayout blockCode instructionFlow 0x3c6 = true :=
  by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem xor_layout :
    let routine : Routine := ⟨xorOffset, xorInstructions.foldl (· ++ ·) #[]⟩
    checkedLayout routine (fun offset => do
      let i ← Crypto.Keccak256.instructionAt xorCode offset
      return (i.width, ← instructionFlow (xorOffset + offset) i)) [(0x40, blockOffset)] 0xb4 = true :=
  by decide +kernel

end Crypto.ChaCha20.RISCV64
