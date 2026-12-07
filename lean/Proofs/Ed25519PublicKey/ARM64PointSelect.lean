import Proofs.SHA512Block.RISCV64GroupEffect
import Proofs.Ed25519PublicKey.ARM64PointMask
import Proofs.HMACSHA256.ARM64Memory
import Std.Tactic.BVDecide

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.SHA512Block.RISCV64 (wordOffset)

def selectWord (s : Arm64.State) := runDecoded mulSelectWord s
def selectAddress (s : Arm64.State) := s.sp + s.readReg64 .x10
def selectOther (s : Arm64.State) := s.sp + (s.readReg64 .x10 + 128#64)

structure SelectGrant (s : Arm64.State) : Prop where
  aligned : s.spAligned = true
  left : s.mem.canRead (selectAddress s) 8 = true
  right : s.mem.canRead (selectOther s) 8 = true
  write : s.mem.canWrite (selectAddress s) 8 = true

structure SelectView (s out : Arm64.State) (bit : Bool) (i : Fin 16) : Prop where
  mem : out.mem = s.mem.write64 (selectAddress s) (s.mem.read64 (if bit then selectOther s else selectAddress s))
  cursor : out.readReg64 .x10 = wordOffset (i.val + 1)
  mask : out.readReg64 .x9 = s.readReg64 .x9
  scalar : out.readReg64 .x20 = s.readReg64 .x20
  index : out.readReg64 .x21 = s.readReg64 .x21
  stack : out.sp = s.sp
  status : out.status = s.status
  pc : out.pc = s.pc + (if i.val + 1 < 16 then 0#64 else 40#64)

private theorem chooseWord (a b : BitVec 64) (bit : Bool) :
    a ^^^ ((b ^^^ a) &&& (if bit then -1#64 else 0#64)) = if bit then b else a := by
  rw [BitVec.xor_comm b a]
  exact xorMaskSelect a b _ bit rfl

private theorem indexBump (i : Fin 16) : wordOffset i.val + 8#64 = wordOffset (i.val + 1) := by
  unfold wordOffset
  rw [Nat.mul_succ, BitVec.ofNat_add]

private theorem selectFlag (i : Fin 16) :
    Arm64.ConditionHolds .CC (Arm64.AddWithCarry64 (wordOffset (i.val + 1)) 18446744073709551487#64 true).2 =
      decide (i.val + 1 < 16) := by revert i; decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem selectWord_effect (s : Arm64.State) (i : Fin 16) (bit : Bool) (ready : SelectGrant s)
    (cursor : s.readReg64 .x10 = wordOffset i.val)
    (mask : s.readReg64 .x9 = if bit then -1#64 else 0#64) :
    SelectView s (selectWord s) bit i := by
  obtain ⟨aligned, left, right, write⟩ := ready
  unfold Arm64.State.spAligned at aligned
  have idx : s.regs.regs 10#5 = wordOffset i.val := cursor
  have maskBits : s.regs.regs 9#5 = if bit then -1#64 else 0#64 := mask
  simp (config := {decide := true}) [selectAddress, selectOther, Arm64.State.readReg64, Arm64.RegFile.read,
    idx] at left right write
  by_cases more : i.val + 1 < 16 <;> constructor <;>
    simp (config := {decide := true}) [selectWord, mulSelectWord, selectAddress, selectOther, runDecoded,
      Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execStr, Arm64.execLogicalShift, Arm64.execAddSubImm,
      Arm64.evalAddSub, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, Arm64.evalAddrMode,
      Arm64.extendVal, Arm64.State.spAligned, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
      Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.setMem, Arm64.State.setPState,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized, Arm64.Memory.writeSized,
      addWithCarry64_add, aligned, left, right, write, idx, maskBits, indexBump, selectFlag,
      more, BitVec.add_assoc]
  all_goals
    let l := s.sp + wordOffset i.val
    let r := s.sp + (wordOffset i.val + 128#64)
    have result := chooseWord (s.mem.read64 l) (s.mem.read64 r) bit
    change s.mem.write64 l (s.mem.read64 l ^^^ ((s.mem.read64 r ^^^ s.mem.read64 l) &&&
      (if bit then -1#64 else 0#64))) = s.mem.write64 l (s.mem.read64 (if bit then r else l))
    rw [result]
    cases bit <;> rfl

end Crypto.Ed25519.PublicKey.ARM64
