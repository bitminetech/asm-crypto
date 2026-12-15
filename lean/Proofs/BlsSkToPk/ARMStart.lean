import Proofs.BlsSkToPk.ARMSetup

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 6500000

namespace Crypto.BlsSkToPk.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)

theorem generator_start (s : State) :
    let t := runDecoded generatorSetup s
    t.readReg64 .x11 = s.pc + 32072#64 ∧ t.readReg64 .x12 = s.sp + 32#64 ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.pc = s.pc + 12#64 ∧ t.status = s.status ∧
    t.readReg64 .x20 = s.readReg64 .x20 := by
  simp (config := {decide := true}) [generator_setup_bytes, Crypto.BlsG1Mul.ARM64.oneSetup,
    addImm, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.readReg64,
    State.writeReg, State.writeReg64, State.advancePC, RegFile.read, RegFile.write,
    addWithCarry64_add, BitVec.add_assoc]

theorem one_start (s : State) :
    let t := runDecoded oneSetup s
    t.readReg64 .x11 = s.pc + 31580#64 ∧ t.readReg64 .x12 = s.sp + 128#64 ∧
    t.mem = s.mem ∧ t.sp = s.sp ∧ t.pc = s.pc + 12#64 ∧ t.status = s.status ∧
    t.readReg64 .x20 = s.readReg64 .x20 := by
  simp (config := {decide := true}) [one_setup_bytes, Crypto.BlsG1Mul.ARM64.oneSetup,
    addImm, runDecoded, execInstWithSvc, execAddSubImm, evalAddSub, State.readReg, State.readReg64,
    State.writeReg, State.writeReg64, State.advancePC, RegFile.read, RegFile.write,
    addWithCarry64_add, BitVec.add_assoc]

end Crypto.BlsSkToPk.ARM64
