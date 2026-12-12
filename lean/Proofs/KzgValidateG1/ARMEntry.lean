import Proofs.KzgValidateG1.ARMScan
import Proofs.BlsKeyValidate.ARMTrace
import Proofs.BlsG1Uncompress.ARMSerial

set_option maxRecDepth 17500
set_option maxHeartbeats 5000000

namespace Crypto.KzgValidateG1.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution Operation)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.Poly1305.ARM64 (run_append call_state)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append frameMem enteredState
  saveCode enter_code save_code_events frameEnterEvents)
open Crypto.BlsG1Uncompress.ARM64 (ScanReads setupEvents readMemoryBytes)

def captureEvents (base sp : Address) : List InstructionObservation :=
  frameEnterEvents base sp 96#64 ++ setupEvents (sp - 96#64) (base + 28#64) 2

structure Captured (s t : State) : Prop where
  stack : t.sp = s.sp - 96#64
  input : t.readReg64 .x19 = s.readReg64 .x0
  output : t.readReg64 .x20 = s.readReg64 .x1
  memory : t.mem = frameMem s 96#64
  pc : t.pc = s.pc + 36#64
  live : t.status = s.status
  observed : decodedEvents capture s = captureEvents s.pc s.sp

theorem capture_effect (s : State) (aligned : s.spAligned = true)
    (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (write : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    Captured s (runDecoded capture s) := by
  have prep : runDecoded capture s =
      runDecoded [mov .x19 .x0, mov .x20 .x1] (enteredState s 96#64) := by
    rw [capture, run_append, enter_code _ _ aligned frameAligned write]
  have observe : decodedEvents capture s = captureEvents s.pc s.sp := by
    rw [capture, decodedEvents_append, save_code_events _ _ aligned frameAligned write,
      enter_code _ _ aligned frameAligned write, captureEvents]
    simp (config := {decide := true}) [decodedEvents, setupEvents, instructionObservation, dataAccesses,
      mov, enteredState, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical,
      State.readReg, State.writeReg, State.readReg64, State.writeReg64, State.setMem,
      State.setPC, State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]
  constructor
  · rw [prep]; rfl
  · rw [prep]
    simp (config := {decide := true}) [runDecoded, mov, enteredState, Arm64.execInstWithSvc,
      Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, State.readReg,
      State.writeReg, State.readReg64, State.writeReg64, State.setMem, State.setPC, State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write]
  · rw [prep]
    simp (config := {decide := true}) [runDecoded, mov, enteredState, Arm64.execInstWithSvc,
      Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, State.readReg,
      State.writeReg, State.readReg64, State.writeReg64, State.setMem, State.setPC, State.advancePC,
      Arm64.RegFile.read, Arm64.RegFile.write]
  · rw [prep]; rfl
  · rw [prep]
    change s.pc + 28#64 + 4#64 + 4#64 = _
    simp [BitVec.add_assoc]
  · rw [prep]; rfl
  · exact observe

def argsEvents (s : State) : List InstructionObservation := setupEvents s.sp s.pc 2

structure ArgumentsPrepared (s t : State) : Prop where
  stack : t.sp = s.sp
  input : t.readReg64 .x0 = s.readReg64 .x19
  output : t.readReg64 .x1 = s.readReg64 .x20
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 8#64
  live : t.status = s.status
  observed : decodedEvents pointArgs s = argsEvents s

theorem prepare_args (s : State) : ArgumentsPrepared s (runDecoded pointArgs s) := by
  constructor <;>
    simp (config := {decide := true}) [pointArgs, argsEvents, decodedEvents, setupEvents, runDecoded,
      instructionObservation, dataAccesses, mov, Arm64.execInstWithSvc, Arm64.execLogicalShift,
      Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
      State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write, BitVec.add_assoc]

def route (s : State) (yes : Bool) : InstructionObservation :=
  ⟨s.pc, s.pc + (if yes then 4#64 else 124#64), s.sp, s.sp, []⟩

theorem dispatch_effect (s : State) :
    execute dispatch s = if s.readReg64 .x9 = 0 then s.advancePC else s.setPC (s.pc + 124#64) := by
  exact Crypto.BlsG1Uncompress.ARM64.nonzero_test s .x9 124

theorem dispatch_observations (s : State) :
    instructionObservation dispatch s = route s (s.readReg64 .x9 == 0) := by
  change (⟨s.pc, (execute dispatch s).pc, s.sp, (execute dispatch s).sp, []⟩ : InstructionObservation) = _
  rw [dispatch_effect]
  by_cases zero : s.readReg64 .x9 = 0
  · rw [if_pos zero]
    simp [route, zero, State.advancePC]
  · rw [if_neg zero]
    simp [route, State.setPC]
    exact zero

theorem dispatch_replay {base : Address} {s : State}
    (pc : s.pc = base + 112#64) (loaded : (imageAt base (.inl ())).CodeLoaded s.mem)
    (live : s.status = .Running) :
    LinkedExecution (imageAt base) s [route s (s.readReg64 .x9 == 0)] (execute dispatch s) := by
  have next : (execute dispatch s).status = .Running := by rw [dispatch_effect]; split <;> exact live
  rw [← dispatch_observations]
  exact branch fragments.2.2.1 (.pure (Crypto.BlsFp2Sqrt.ARM64.compare_branch_pure true .x9 124))
    pc (by decide) loaded live next

end Crypto.KzgValidateG1.ARM64
