import Proofs.BlsG1Neg.ARM64ActualStage
import Proofs.Poly1305.ARM64CallerFrame

namespace Crypto.BlsG1Neg.ARM64Actual
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (callerEnter enter_caller reserveLocals run_append)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem)

structure Captured (initial state : Arm64.State) : Prop where
  src : state.readReg64 .x19 = initial.readReg64 .x0
  dst : state.readReg64 .x20 = initial.readReg64 .x1
  stack : state.sp = initial.sp - 144#64
  memory : state.mem = frameMem initial 96#64
  pc : state.pc = initial.pc + 40#64
  live : state.status = initial.status

def captured (s : Arm64.State) := runDecoded entry s

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem capture_effect (s : Arm64.State) (aligned : s.spAligned = true)
    (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8*i.val)) 8 = true) :
    Captured s (captured s) := by
  unfold captured
  change Captured s (runDecoded (callerEnter 48 ++
    [.logicalShift .W64 .ORR .x19 .xzr .x0 .LSL 0, .logicalShift .W64 .ORR .x20 .xzr .x1 .LSL 0]) s)
  rw [run_append, enter_caller _ _ aligned frameAligned writable]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp (config := {decide := true}) [reserveLocals, enteredState, runDecoded,
      Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
      Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
      Arm64.State.setMem, Arm64.State.setPC, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
      BitVec.add_assoc, BitVec.sub_sub]

theorem args_effect (s : Arm64.State) :
    runDecoded args s = (s.writeReg64 .x0 s.sp |>.writeReg64 .x1 (s.readReg64 .x20 + 48#64) |>.setPC (s.pc + 8#64)) := by
  simp (config := {decide := true}) [args, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.readReg64,
    Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.State.setPC, Arm64.RegFile.read,
    Arm64.RegFile.write, addWithCarry64_add, BitVec.add_assoc]

#print axioms capture_effect
#print axioms args_effect
end Crypto.BlsG1Neg.ARM64Actual
