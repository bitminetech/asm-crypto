import Models.Poly1305Image
import Proofs.Poly1305.Layout
import Proofs.ChaCha20.RISCV64Code

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (Addr Reg CPU)
open Crypto.HMACSHA256 (Routine Flow)
open Crypto.Keccak256 (decodeSequence instructionAt)

inductive Op where
  | core (op : Crypto.ChaCha20.RISCV64.Op)
  | mul (high : Bool) (dst lhs rhs : Reg)
  | sltu (dst lhs rhs : Reg)
  deriving DecidableEq

def Op.width : Op → Nat
  | .core op => op.width
  | .mul .. | .sltu .. => 4

def Op.step : Op → CPU → CPU
  | .core op, s => op.step s
  | .mul high dst lhs rhs, s =>
    let product := (s.reg lhs).toNat * (s.reg rhs).toNat
    (s.advance 4).put dst (BitVec.ofNat 64 (if high then product / 2 ^ 64 else product))
  | .sltu dst lhs rhs, s =>
    (s.advance 4).put dst (if (s.reg lhs).toNat < (s.reg rhs).toNat then 1 else 0)

private def field (word offset size : Nat) : Nat := (word >>> offset) % 2 ^ size

private def reg (n : Nat) : Reg := BitVec.ofNat 5 n

def decodeChunk (bytes : Array UInt8) : Option Op := do
  let routine : Routine := ⟨0, bytes⟩
  let low ← routine.readLittle 0 2
  if low % 4 = 3 then
    let word ← routine.readLittle 0 4
    if word % 128 = 0x33 then
      let dst := reg (field word 7 5)
      let a := reg (field word 15 5)
      let b := reg (field word 20 5)
      let funct3 := field word 12 3
      let funct7 := field word 25 7
      if funct7 = 1 ∧ (funct3 = 0 ∨ funct3 = 3) then return .mul (funct3 == 3) dst a b
      if funct7 = 0 ∧ funct3 = 3 then return .sltu dst a b
  if low % 4 = 0 ∧ (field low 13 3 = 3 ∨ field low 13 3 = 7) then
    let base := reg (8 + field low 7 3)
    let r := reg (8 + field low 2 3)
    let off := BitVec.ofNat 64 (8 * field low 10 3 + 64 * field low 5 2)
    let op := if field low 13 3 = 3 then Crypto.RISCV64.Op.load .double r base off
      else Crypto.RISCV64.Op.store .double r base off
    return .core (.core (.scalar ⟨op, 2⟩))
  if low % 4 = 1 ∧ field low 13 3 = 3 then
    let dst := field low 7 5
    let imm := 32 * field low 12 1 + field low 2 5
    if dst ≠ 0 ∧ dst ≠ 2 ∧ imm ≠ 0 then
      let value := (BitVec.ofNat 6 imm ++ 0#12).signExtend 64
      return .core (.core (.scalar ⟨.addi (reg dst) 0 value, 2⟩))
  if low % 4 = 1 ∧ field low 13 3 = 4 ∧ field low 10 2 = 2 then
    let dst := reg (8 + field low 7 3)
    let mask := BitVec.ofNat 6 (32 * field low 12 1 + field low 2 5)
    return .core (.core (.scalar ⟨.andi dst dst (mask.signExtend 64), 2⟩))
  return .core (← Crypto.ChaCha20.RISCV64.decodeChunk bytes)

def decoded (bytes : List (Array UInt8)) : Option (List (Nat × Op)) :=
  decodeSequence decodeChunk Op.width (Crypto.Keccak256.byteLength bytes) 0 bytes

def flow (offset : Nat) (op : Op) : Option Flow :=
  match op with
  | .core op => Crypto.ChaCha20.RISCV64.instructionFlow offset op
  | .mul .. | .sltu .. => some .next

private def layout := linkedLayout decodeChunk Op.width flow

def chachaBlockOffset : Nat := 0x210
def chachaXorOffset : Nat := chachaBlockOffset + Crypto.ChaCha20.RISCV64.xorOffset

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem helper_layouts :
    layout initOffset initInstructions [] (initSize - 2) = true ∧
    layout blocksOffset blocksInstructions [] (blocksSize - 2) = true ∧
    layout emitOffset emitInstructions [] (emitSize - 2) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 16000000 in
theorem mac_layout :
    layout macOffset macInstructions [(0x30, initOffset), (0x3e, blocksOffset), (0x7e, blocksOffset), (0x86, emitOffset)]
      (macSize - 2) = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 18000000 in
theorem aead_layouts :
    layout encryptOffset encryptInstructions
      [(0x48, chachaBlockOffset), (0x50, initOffset), (0x68, chachaXorOffset), (0x7a, blocksOffset), (0x86, blocksOffset), (0x9a, blocksOffset), (0xa2, emitOffset)]
      (encryptSize - 2) = true ∧
    layout decryptOffset decryptInstructions
      [(0x52, chachaBlockOffset), (0x5a, initOffset), (0x72, blocksOffset), (0x7e, blocksOffset), (0x92, blocksOffset), (0x9a, emitOffset), (0xda, chachaXorOffset)]
      (decryptSize - 2) = true := by decide +kernel

end Crypto.Poly1305.RISCV64
