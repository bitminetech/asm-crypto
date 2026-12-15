import Proofs.BlsAggregateKeys.ARMGate

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 6500000

namespace Crypto.BlsAggregateKeys.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)

theorem validateArgs_bytes : validateArgs =
    [Crypto.X25519.Mul.ARM64.mov .x0 .x21, addImm .x1 .sp 144] := by decide +kernel

theorem validateArgs_effect (s : State) :
    let t := runDecoded validateArgs s
    t.readReg64 .x0 = s.readReg64 .x21 ∧
    t.readReg64 .x1 = s.sp + 144#64 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.pc = s.pc + 8#64 ∧ t.status = s.status := by
  simp (config := {decide := true}) [validateArgs_bytes, Crypto.X25519.Mul.ARM64.mov, execLogicalShift, evalLogical,shiftVal,shift64, execMoveWide,
    addImm, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.readReg64,
    State.writeReg, State.writeReg64, State.advancePC, RegFile.read, RegFile.write,
    addWithCarry64_add, BitVec.add_assoc]

theorem addArgs_bytes : addArgs =
    [addImm .x0 .sp 0, addImm .x1 .sp 144, addImm .x2 .sp 288] := by decide +kernel

theorem addArgs_effect (s : State) :
    let t := runDecoded addArgs s
    t.readReg64 .x0 = s.sp ∧
    t.readReg64 .x1 = s.sp + 144#64 ∧
    t.readReg64 .x2 = s.sp + 288#64 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.pc = s.pc + 12#64 ∧ t.status = s.status := by
  simp (config := {decide := true}) [addArgs_bytes, execMoveWide,
    addImm, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.readReg64,
    State.writeReg, State.writeReg64, State.advancePC, RegFile.read, RegFile.write,
    addWithCarry64_add, BitVec.add_assoc]

end Crypto.BlsAggregateKeys.ARM64
