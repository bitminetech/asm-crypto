import Proofs.BlsSkToPk.ARMGate

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 6500000

namespace Crypto.BlsSkToPk.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)

theorem mulArgs_bytes : mulArgs =
    [addImm .x0 .sp 32, addImm .x1 .sp 0, addImm .x2 .sp 176] := by decide +kernel

theorem mulArgs_effect (s : State) :
    let t := runDecoded mulArgs s
    t.readReg64 .x0 = s.sp + 32#64 ∧ t.readReg64 .x1 = s.sp ∧
    t.readReg64 .x2 = s.sp + 176#64 ∧ t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.pc = s.pc + 12#64 ∧ t.status = s.status := by
  simp (config := {decide := true}) [mulArgs_bytes, execMoveWide,
    addImm, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.readReg64,
    State.writeReg, State.writeReg64, State.advancePC, RegFile.read, RegFile.write,
    addWithCarry64_add, BitVec.add_assoc]

theorem compressArgs_bytes : compressArgs =
    [addImm .x0 .sp 176, addImm .x1 .x20 0] := by decide +kernel

theorem compressArgs_effect (s : State) :
    let t := runDecoded compressArgs s
    t.readReg64 .x0 = s.sp + 176#64 ∧ t.readReg64 .x1 = s.readReg64 .x20 ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.pc = s.pc + 8#64 ∧ t.status = s.status := by
  simp (config := {decide := true}) [compressArgs_bytes, execMoveWide,
    addImm, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.readReg64,
    State.writeReg, State.writeReg64, State.advancePC, RegFile.read, RegFile.write,
    addWithCarry64_add, BitVec.add_assoc]

theorem success_bytes : success =
    [.moveWide .W64 .MOVZ .x0 0 0] := by decide +kernel

theorem success_effect (s : State) :
    let t := runDecoded success s
    t.readReg64 .x0 = 0#64 ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.pc = s.pc + 4#64 ∧ t.status = s.status := by
  simp (config := {decide := true}) [success_bytes, execMoveWide,
    addImm, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.readReg64,
    State.writeReg, State.writeReg64, State.advancePC, RegFile.read, RegFile.write,
    addWithCarry64_add, BitVec.add_assoc]

end Crypto.BlsSkToPk.ARM64
