import Proofs.BlsG2Mul.ARMSelect

set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Mul.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.BlsG2MulProfileImage

def offset (i : Nat) : BitVec 64 := BitVec.ofNat 64 (8 * i)

def latchCode : List Instr :=
  [.addSubImm .W64 .ADD .x13 .x13 8 false,
   .addSubImm .W64 .SUBS .xzr .x13 288 false,
   .bCond .NE (-28#64)]

theorem latch_code :
    ((arm64Instructions.drop 90).take 3).mapM Crypto.Keccak256.ARM64.decodeChunk = some latchCode := by
  decide +kernel

theorem offset_bump (i : Fin 36) : offset i.val + 8#64 = offset (i.val + 1) := by
  unfold offset
  rw [Nat.mul_succ, BitVec.ofNat_add]

private theorem latch_zero (i : Fin 36) :
    (AddWithCarry64 (offset (i.val + 1)) 18446744073709551327#64 true).2.z =
      decide (i.val + 1 = 36) := by revert i; decide +kernel

structure LatchView (s out : State) (i : Fin 36) : Prop where
  cursor : out.readReg64 .x13 = offset (i.val + 1)
  bit : out.readReg64 .x10 = s.readReg64 .x10
  point : out.readReg64 .x20 = s.readReg64 .x20
  output : out.readReg64 .x19 = s.readReg64 .x19
  index : out.readReg64 .x21 = s.readReg64 .x21
  scalar : out.readReg64 .x22 = s.readReg64 .x22
  scratch : out.readReg64 .x14 = s.readReg64 .x14
  stack : out.sp = s.sp
  mem : out.mem = s.mem
  status : out.status = s.status
  pc : out.pc = s.pc + (if i.val + 1 ≠ 36 then -20#64 else 12#64)

theorem latch_effect (s : State) (i : Fin 36) (hc : s.readReg64 .x13 = offset i.val) :
    LatchView s (runDecoded latchCode s) i := by
  have idx : s.regs.regs 13#5 = offset i.val := hc
  by_cases last : i.val = 35
  · have more : ¬ (i.val + 1 ≠ 36) := by omega
    constructor <;>
      simp (config := {decide := true}) [latchCode, runDecoded, execInstWithSvc, execAddSubImm,
        evalAddSub, ConditionHolds, State.readReg, State.readReg64, State.writeReg,
        State.writeReg64, State.advancePC, State.setPC, State.setPState, RegFile.read, RegFile.write,
        addWithCarry64_add, idx, offset_bump, latch_zero, more, last, BitVec.add_assoc]
  · have more : i.val + 1 ≠ 36 := by omega
    constructor <;>
      simp (config := {decide := true}) [latchCode, runDecoded, execInstWithSvc, execAddSubImm,
        evalAddSub, ConditionHolds, State.readReg, State.readReg64, State.writeReg,
        State.writeReg64, State.advancePC, State.setPC, State.setPState, RegFile.read, RegFile.write,
        addWithCarry64_add, idx, offset_bump, latch_zero, more, last, BitVec.add_assoc]

#print axioms latch_code
#print axioms latch_effect
end Crypto.BlsG2Mul.ARM64
