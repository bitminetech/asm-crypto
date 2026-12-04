import Proofs.KzgFrFromBytes.ARMCode
import Proofs.KzgFrFromBytes.Compare
import Proofs.KzgFrSub.ARMEffects

namespace Crypto.Kzg.FrFromBytes.ARM64

open Arm64
open Crypto.P256.ModAdd (Word Words subWord subLimbs)
open Crypto.ARM64.Imported (runDecoded trace_read_write_reg64)

def numberRegs (s : State) : Words :=
  ⟨s.readReg64 .x9, s.readReg64 .x10, s.readReg64 .x11, s.readReg64 .x12⟩

def modulusRegs (s : State) : Words :=
  ⟨s.readReg64 .x2, s.readReg64 .x3, s.readReg64 .x4, s.readReg64 .x5⟩

private theorem sub_carry (a b : Word) (carry : Bool) :
    (AddWithCarry64 a (~~~b) carry).2.c = !(subWord a b (!carry)).2 := by
  simpa only [Bool.not_not] using (Crypto.P256.ModAdd.ARM64.subtract_with_borrow a b (!carry)).2

structure Comparison (s t : State) : Prop where
  carry : t.pstate.c = !(subLimbs (numberRegs s) (modulusRegs s)).2
  registers : t.regs = s.regs
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  status : t.status = s.status
  pc : t.pc = s.pc + 16#64

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem comparison_effect (s : State) : Comparison s (runDecoded compareLimbs s) := by
  constructor <;> simp (config := {decide := true})
    [compareLimbs, runDecoded, execInstWithSvc, execAddSubCarry, execAddSubShift, evalAddSub, shiftVal,
      shift64, State.readReg, State.writeReg, trace_read_write_reg64, numberRegs, modulusRegs,
      subLimbs, Reg.x9, Reg.x10, Reg.x11, Reg.x12, Reg.x2, Reg.x3, Reg.x4, Reg.x5, Reg.xzr,
      sub_carry, State.readReg64, RegFile.read, State.setPState, State.advancePC, BitVec.add_assoc]

theorem test_effect (s : State) :
    runDecoded [test] s =
      s.setPC (s.pc + if s.pstate.c then BitVec.ofNat 64 (arm64RejectOffset - arm64CompareOffset) else 4#64) := by
  cases condition : s.pstate.c <;> simp [runDecoded, test, execInstWithSvc, ConditionHolds,
    condition, State.advancePC, State.setPC]

end Crypto.Kzg.FrFromBytes.ARM64
