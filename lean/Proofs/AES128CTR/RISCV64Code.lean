import Models.AES128CTRImage
import Proofs.AES128CTR.Layout
import Proofs.Poly1305.RISCV64Replay

namespace Crypto.AES128CTR.RISCV64

open Crypto.HMACSHA256 (Routine Flow)
open Crypto.RISCV64 (Addr Reg CPU Access)

inductive Op where
  | core (op : Crypto.Poly1305.RISCV64.Op)
  | loadUnsignedWord (dst base : Reg) (offset : Addr)
  | setIfZero (dst src : Reg)
  | xorImmediate (dst src : Reg) (imm : Addr)
  | branchNonnegative (src : Reg) (displacement : Addr)
  deriving DecidableEq

def Op.width : Op → Nat
  | .core op => op.width
  | _ => 4

def Op.step : Op → CPU → CPU
  | .core op, s => op.step s
  | .loadUnsignedWord d b off, s => (s.advance 4).put d ((s.mem.read32 (s.reg b + off)).zeroExtend 64)
  | .setIfZero d r, s => (s.advance 4).put d (if s.reg r = 0 then 1 else 0)
  | .xorImmediate d r imm, s => (s.advance 4).put d (s.reg r ^^^ imm)
  | .branchNonnegative r disp, s => if 0 ≤ (s.reg r).toInt then {s with pc := s.pc + disp} else s.advance 4

def Op.accesses : Op → CPU → List Access
  | .core op, s => op.accesses s
  | .loadUnsignedWord _ b off, s => [.fetch s.pc 4, .read (s.reg b + off) .word]
  | _, s => [.fetch s.pc 4]

private def field (word offset size : Nat) : Nat := (word >>> offset) % 2 ^ size
private def reg (n : Nat) : Reg := BitVec.ofNat 5 n

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (.core (.core (.scalar ⟨op, width⟩)))

def decodeChunk (bytes : Array UInt8) : Option Op := do
  if let some op := Crypto.Poly1305.RISCV64.decodeChunk bytes then
    return .core op
  let routine : Routine := ⟨0, bytes⟩
  let short ← routine.readLittle 0 2
  if short % 4 = 1 ∧ field short 10 6 = 0x23 ∧ field short 5 2 = 3 then
    let d := reg (8 + field short 7 3)
    return scalar (.and d d (reg (8 + field short 2 3))) 2
  if short % 4 = 2 ∧ field short 13 3 = 6 then
    let src := reg (field short 2 5)
    let off := BitVec.ofNat 64 (field short 9 4 * 4 + field short 7 2 * 64)
    return scalar (.store .word src 2#5 off) 2
  guard (short % 4 = 3)
  let word ← routine.readLittle 0 4
  let opcode := word % 128
  let funct3 := field word 12 3
  let dst := reg (field word 7 5)
  let src := reg (field word 15 5)
  let imm := BitVec.ofNat 12 (field word 20 12)
  match opcode, funct3 with
  | 0x03, 6 => return .loadUnsignedWord dst src (imm.signExtend 64)
  | 0x13, 3 =>
    guard (imm = 1)
    return .setIfZero dst src
  | 0x13, 4 => return .xorImmediate dst src (imm.signExtend 64)
  | 0x1b, 0 => return .core (.core (.addImmediateWord dst src (imm.signExtend 32) 4))
  | 0x63, 5 =>
    guard (field word 20 5 = 0)
    let disp := BitVec.ofNat 13 (4096 * field word 31 1 + 2048 * field word 7 1 +
      32 * field word 25 6 + 2 * field word 8 4)
    return .branchNonnegative src (disp.signExtend 64)
  | _, _ => failure

def flow (offset : Nat) (op : Op) : Option Flow :=
  match op with
  | .core op => Crypto.Poly1305.RISCV64.flow offset op
  | .branchNonnegative _ disp => some (.branch ((offset : Int) + disp.toInt))
  | _ => some .next

private def layout := checkedRoutine decodeChunk Op.width flow

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
theorem ctr_layout :
    layout ctrOffset ctrInstructions [(0x5c, expandOffset), (0x7c, ctrXorOffset)] (ctrSize - 2) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
theorem expand_layout :
    layout expandOffset expandInstructions
      [(0x70, bitsliceOffset), (0x76, sboxOffset), (0x7e, bitsliceOffset), (0xe4, bitsliceOffset)]
      (expandSize - 2) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
theorem ctr_xor_layout :
    layout ctrXorOffset ctrXorInstructions [(0x174, encrypt4Offset)] (ctrXorSize - 2) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 26000000 in
theorem encrypt4_layout :
    layout encrypt4Offset encrypt4Instructions
      [(0x24, bitsliceOffset), (0x50, sboxOffset), (0x64, mixOffset), (0x74, bitsliceOffset)]
      (encrypt4Size - 2) = true := by
  decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 28000000 in
theorem helper_layouts :
    layout bitsliceOffset bitsliceInstructions [] (bitsliceSize - 2) = true ∧
    layout sboxOffset sboxInstructions [] (sboxSize - 2) = true ∧
    layout mixOffset mixInstructions [] (mixSize - 2) = true := by
  decide +kernel

end Crypto.AES128CTR.RISCV64
