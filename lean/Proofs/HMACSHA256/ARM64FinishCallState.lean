import Proofs.HMACSHA256.FinishProfileCalls

namespace Crypto.HMACSHA256.ARM64

open Crypto.ARM64.Imported
open FinishProfile
open KeyProfile (System)

set_option maxRecDepth 8192

def finishInnerArgs (s : Arm64.State) : Arm64.State :=
  let saved := (s.writeReg64 .x19 (s.readReg64 .x1)).writeReg64 .x20 (s.readReg64 .x2)
  ((saved.writeReg64 .x1 (s.sp + 184#64)).setPC (s.pc + 12#64))

def finishOuterArgs (s : Arm64.State) : Arm64.State :=
  (((s.writeReg64 .x0 (s.sp + 96#64)).writeReg64 .x1 (s.readReg64 .x20)).setPC (s.pc + 8#64))

def profileInnerCall (os : System) (fast : Bool) (base : Addr) (s : Arm64.State) : Arm64.State :=
  (innerCallState s).setPC (armSHATarget os fast base)

def profileOuterCall (os : System) (fast : Bool) (base : Addr) (s : Arm64.State) : Arm64.State :=
  (outerCallState s).setPC (armSHATarget os fast base)

theorem finish_inner_args (os : System) (fast : Bool) (s : Arm64.State) :
    runRange (armFinish os fast) 0x1c 3 s = some (finishInnerArgs s) := by
  rw [finish_local_run os fast .innerArgs]
  have decoder : decodeRange finish 0x1c 3 = some [
      .logicalShift .W64 .ORR .x19 .xzr .x1 .LSL 0,
      .logicalShift .W64 .ORR .x20 .xzr .x2 .LSL 0,
      .addSubImm .W64 .ADD .x1 .sp 184#12 false] := by decide +kernel
  unfold runRange
  rw [decoder]
  simp (config := { decide := true }) [runDecoded, finishInnerArgs, Arm64.execInstWithSvc,
    Arm64.evalAddSub, Arm64.execAddSubImm, Arm64.execLogicalShift, Arm64.evalLogical,
    Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64,
    Arm64.Reg.x19, Arm64.Reg.x20, Arm64.Reg.x1, Arm64.Reg.x2,
    addWithCarry64_add, BitVec.add_assoc, Arm64.State.setPC, Arm64.State.advancePC, Arm64.State.writeReg64,
    Arm64.RegFile.write, Arm64.RegFile.read]

theorem finish_outer_args (os : System) (fast : Bool) (s : Arm64.State) :
    runRange (armFinish os fast) 0x94 2 s = some (finishOuterArgs s) := by
  rw [finish_local_run os fast .outerArgs]
  have decoder : decodeRange finish 0x94 2 = some [
      .addSubImm .W64 .ADD .x0 .sp 96#12 false,
      .logicalShift .W64 .ORR .x1 .xzr .x20 .LSL 0] := by decide +kernel
  unfold runRange
  rw [decoder]
  simp (config := { decide := true }) [runDecoded, finishOuterArgs, Arm64.execInstWithSvc,
    Arm64.evalAddSub, Arm64.execAddSubImm, Arm64.execLogicalShift, Arm64.evalLogical,
    Arm64.shiftVal, Arm64.shift64, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64,
    Arm64.Reg.x0, Arm64.Reg.x1, Arm64.Reg.x20,
    addWithCarry64_add, BitVec.add_assoc, Arm64.State.setPC, Arm64.State.advancePC, Arm64.State.writeReg64,
    Arm64.RegFile.write, Arm64.RegFile.read]

theorem finish_inner_branch (os : System) (fast : Bool) (base : Addr) (s : Arm64.State)
    (pc : s.pc = base + 0x1c#64) :
    runRange (armFinish os fast) armInnerCall 1 (finishInnerArgs s) = some (profileInnerCall os fast base s) := by
  have branch : (finishInnerArgs s).pc = base + BitVec.ofNat 64 FinishCallSite.inner.offset := by
    change s.pc + 12#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  change runRange (armFinish os fast) FinishCallSite.inner.offset 1 _ = _
  rw [relocated_finish_call os fast base .inner _ branch]
  simp [relocatedFinishCall, finishInnerArgs, profileInnerCall, innerCallState,
    Arm64.State.setPC, Arm64.State.writeReg64, BitVec.add_assoc]

theorem finish_outer_branch (os : System) (fast : Bool) (base : Addr) (s : Arm64.State)
    (pc : s.pc = base + 0x94#64) :
    runRange (armFinish os fast) armOuterCall 1 (finishOuterArgs s) = some (profileOuterCall os fast base s) := by
  have branch : (finishOuterArgs s).pc = base + BitVec.ofNat 64 FinishCallSite.outer.offset := by
    change s.pc + 8#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  change runRange (armFinish os fast) FinishCallSite.outer.offset 1 _ = _
  rw [relocated_finish_call os fast base .outer _ branch]
  simp [relocatedFinishCall, finishOuterArgs, profileOuterCall, outerCallState,
    Arm64.State.setPC, Arm64.State.writeReg64, BitVec.add_assoc]

end Crypto.HMACSHA256.ARM64
