import Proofs.SHA512Block.ARM64OneBlockCall

namespace Crypto.SHA512OneShot.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add addWithCarry64_sub)
open Crypto.SHA512Block.ARM64

def blockGate := blockEntry.take 2
def blockSetup := blockEntry.drop 2
def blockLatch := blockReturn.take 2

structure GateView (s out : Arm64.State) : Prop where
  memory : out.mem = s.mem
  stack : out.sp = s.sp - 640#64
  registers : out.regs = s.regs
  cursor : out.pc = s.pc + (if s.readReg64 .x2 = 0#64 then 916#64 else 8#64)
  status : out.status = s.status

private theorem allocation (s : Arm64.State) :
    Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .SUB .sp .sp 640#12 false) s =
      {s with sp := s.sp - 640#64, pc := s.pc + 4#64} := by
  have amount := addWithCarry64_sub s.sp 640#64
  have complement : (~~~640#64) = 18446744073709550975#64 := rfl
  rw [complement] at amount
  let allocated : Arm64.State := {
    s with
    sp := (Arm64.AddWithCarry64 s.sp 18446744073709550975#64 true).1
    pc := s.pc + 4#64 }
  change allocated = _
  unfold allocated
  rw [amount]

set_option maxHeartbeats 2000000 in
theorem blockGate_effect (s : Arm64.State) : GateView s (runDecoded blockGate s) := by
  have route : runDecoded blockGate s =
      Arm64.execInstWithSvc Arm64.noSyscalls (.cbz .W64 false .x2 912#64)
        (Arm64.execInstWithSvc Arm64.noSyscalls (.addSubImm .W64 .SUB .sp .sp 640#12 false) s) := rfl
  rw [route, allocation]
  by_cases empty : s.readReg64 .x2 = 0#64
  · have count : s.regs.regs 2#5 = 0#64 := empty
    constructor <;>
      simp (config := {decide := true}) [Arm64.execInstWithSvc, Arm64.State.readReg, Arm64.State.readReg64,
        Arm64.RegFile.read, count, Arm64.State.setPC, BitVec.add_assoc]
  · have count : s.regs.regs 2#5 ≠ 0#64 := empty
    constructor <;>
      simp (config := {decide := true}) [Arm64.execInstWithSvc, Arm64.State.readReg, Arm64.State.readReg64,
        Arm64.RegFile.read, count, Arm64.State.advancePC, BitVec.add_assoc]

theorem blockSetup_effect (s : Arm64.State) :
    runDecoded blockSetup s = ((s.writeReg64 .x4 s.sp).writeReg64 .x15 16#64).setPC (s.pc + 8#64) := by
  simp (config := {decide := true}) [blockSetup, blockEntry, runDecoded, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.execMoveWide, Arm64.State.readReg, Arm64.State.writeReg,
    Arm64.State.readReg64, Arm64.State.writeReg64, Arm64.State.setPC, Arm64.State.advancePC, Arm64.RegFile.write,
    addWithCarry64_add, BitVec.add_assoc]

structure LatchView (s out : Arm64.State) (remaining : BitVec 64) : Prop where
  memory : out.mem = s.mem
  stack : out.sp = s.sp
  count : out.readReg64 .x2 = remaining
  hash : hashAddress out = hashAddress s
  cursor : out.pc = s.pc + (if remaining = 0#64 then 8#64 else -900#64)
  status : out.status = s.status

set_option maxHeartbeats 2500000 in
theorem blockLatch_effect (s : Arm64.State) (remaining : BitVec 64)
    (count : s.readReg64 .x2 = remaining + 1#64) :
    LatchView s (runDecoded blockLatch s) remaining := by
  have raw : s.regs.regs 2#5 = remaining + 1#64 := count
  have result := addWithCarry64_sub (remaining + 1#64) 1#64
  have complement : (~~~1#64) = 18446744073709551614#64 := rfl
  rw [complement, BitVec.add_sub_cancel] at result
  have taken : Arm64.ConditionHolds .NE
      (Arm64.AddWithCarry64 (remaining + 1#64) 18446744073709551614#64 true).2 =
        (remaining != 0#64) := by
    change Bool.not ((Arm64.AddWithCarry64 (remaining + 1#64) 18446744073709551614#64 true).1 == 0#64) =
      Bool.not (remaining == 0#64)
    rw [result]
  by_cases empty : remaining = 0#64 <;> constructor <;>
    simp (config := {decide := true}) [blockLatch, blockReturn, runDecoded, Arm64.execInstWithSvc,
      Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg,
      Arm64.State.advancePC, Arm64.State.readReg64, Arm64.State.setPState, Arm64.State.writeReg64,
      Arm64.RegFile.read, Arm64.RegFile.write, Arm64.State.setPC, raw, result, taken, empty, BitVec.add_assoc, hashAddress]

end Crypto.SHA512OneShot.ARM64
