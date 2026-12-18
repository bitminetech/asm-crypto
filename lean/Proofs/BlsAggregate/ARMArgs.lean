import Proofs.BlsAggregate.ARMCapture

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 6500000

namespace Crypto.BlsAggregate.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)

theorem parseArgs_bytes : parseArgs =
    [Crypto.X25519.Mul.ARM64.mov .x0 .x21, addImm .x1 .sp 288] := by decide +kernel

theorem parseArgs_effect (s : State) :
    let t := runDecoded parseArgs s
    t.readReg64 .x0 = s.readReg64 .x21 ∧
    t.readReg64 .x1 = s.sp + 288#64 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.pc = s.pc + 8#64 ∧ t.status = s.status := by
  simp (config := {decide := true}) [parseArgs_bytes, Crypto.X25519.Mul.ARM64.mov, execLogicalShift, evalLogical,shiftVal,shift64,
    addImm, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.readReg64,
    State.writeReg, State.writeReg64, State.advancePC, RegFile.read, RegFile.write,
    addWithCarry64_add, BitVec.add_assoc]

theorem addArgs_bytes : addArgs =
    [addImm .x0 .x23 0, addImm .x1 .sp 288, addImm .x2 .x24 0] := by decide +kernel

theorem addArgs_effect (s : State) :
    let t := runDecoded addArgs s
    t.readReg64 .x0 = s.readReg64 .x23 ∧
    t.readReg64 .x1 = s.sp + 288#64 ∧
    t.readReg64 .x2 = s.readReg64 .x24 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.pc = s.pc + 12#64 ∧ t.status = s.status := by
  simp (config := {decide := true}) [addArgs_bytes,
    addImm, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.readReg64,
    State.writeReg, State.writeReg64, State.advancePC, RegFile.read, RegFile.write,
    addWithCarry64_add, BitVec.add_assoc]

theorem compressArgs_bytes : compressArgs =
    [addImm .x0 .x23 0, addImm .x1 .x20 0] := by decide +kernel

theorem compressArgs_effect (s : State) :
    let t := runDecoded compressArgs s
    t.readReg64 .x0 = s.readReg64 .x23 ∧
    t.readReg64 .x1 = s.readReg64 .x20 ∧
    t.readReg64 .x20 = s.readReg64 .x20 ∧
    t.readReg64 .x21 = s.readReg64 .x21 ∧
    t.readReg64 .x22 = s.readReg64 .x22 ∧
    t.readReg64 .x23 = s.readReg64 .x23 ∧
    t.readReg64 .x24 = s.readReg64 .x24 ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.pc = s.pc + 8#64 ∧ t.status = s.status := by
  simp (config := {decide := true}) [compressArgs_bytes,
    addImm, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.readReg64,
    State.writeReg, State.writeReg64, State.advancePC, RegFile.read, RegFile.write,
    addWithCarry64_add, BitVec.add_assoc]

#print axioms parseArgs_bytes
#print axioms parseArgs_effect
#print axioms addArgs_bytes
#print axioms addArgs_effect
#print axioms compressArgs_bytes
#print axioms compressArgs_effect

end Crypto.BlsAggregate.ARM64
