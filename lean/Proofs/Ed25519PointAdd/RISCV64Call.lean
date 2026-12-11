import Proofs.Ed25519PointAdd.RISCV64Code
import Proofs.Ed25519PointEncode.RISCV64FieldTail

namespace Crypto.Ed25519.PointAdd.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText segmentFromLoadedText
  BorrowedPhase borrowedSegmentFromPermissions forwardEven)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.Keccak256 (byteLength)
open Crypto.Baseline (BorrowScope)

def SlotAddress (base : Addr) (s : CPU) : Slot → Addr
  | .coefficient => base + BitVec.ofNat 64 coefficientOffset
  | .local off => s.reg 2#5 + BitVec.ofNat 64 off
  | .output off => s.reg 8#5 + BitVec.ofNat 64 off

structure CallRegisters (s t : CPU) (i : Cursor) : Prop where
  pc : t.pc = s.pc + BitVec.ofNat 64 (fieldOffset (stage i).operation - callStart i)
  link : t.reg 1#5 = s.pc + BitVec.ofNat 64 ((callCode i).map Op.width).sum
  left : t.reg 10#5 = SlotAddress (s.pc - BitVec.ofNat 64 (callStart i)) s (stage i).left
  right : t.reg 11#5 = SlotAddress (s.pc - BitVec.ofNat 64 (callStart i)) s (stage i).right
  result : t.reg 12#5 = SlotAddress (s.pc - BitVec.ofNat 64 (callStart i)) s (stage i).dst
  stack : t.reg 2#5 = s.reg 2#5
  resultBase : t.reg 8#5 = s.reg 8#5
  memory : t.mem = s.mem
  clean : dataEvents (callCode i) s = []

private theorem startComputes (i : Cursor) :
    callStart i = #[250, 260, 270, 280, 290, 300, 310, 320, 336, 346, 356, 366, 376, 386, 396, 406, 418, 430][i.val]! := by fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem callRegisters (s : CPU) (i : Cursor) :
    CallRegisters s (execute (callCode i) s) i := by
  fin_cases i <;> constructor <;>
    simp (config := {decide := true}) [callCode, argumentCode, stage, stages, callSite, startComputes, callIndex,
      fieldOffset, mulOffset, addOffset, subOffset, coefficientOffset, setup, SlotAddress, execute, Crypto.Poly1305.RISCV64.scalar,
      Op.width, Op.step, Op.accesses, dataEvents, Crypto.ChaCha20.RISCV64.Op.width,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.accesses,
      Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step,
      Crypto.RISCV64.reg_write, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_put,
      CPU.reg, CPU.advance, CPU.put,
      BitVec.add_assoc] <;> bv_omega

end Crypto.Ed25519.PointAdd.RISCV64
