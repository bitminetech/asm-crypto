import Proofs.BlsSkToPk.ARMFrame
import Proofs.BlsG1Uncompress.ARMDispatch
import Proofs.HMACSHA256.ARM64FrameTrace

set_option maxRecDepth 14000
set_option maxHeartbeats 3500000

namespace Crypto.BlsSkToPk.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (addImm subImm reserveLocals reserve_locals)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append enter_code enteredState
  frameEnterEvents saveCode save_code_events)
open Crypto.BlsG1Uncompress.ARM64 (setupEvents)
open Crypto.X25519.Mul.ARM64 (mov)

def captureEvents (pc sp : Address) : List InstructionObservation :=
  frameEnterEvents pc sp 96#64 ++
    [⟨pc + 28#64, pc + 32#64, sp - 96#64, sp - 416#64, []⟩] ++
    setupEvents (sp - 416#64) (pc + 32#64) 4

private theorem reserve_event (s : State) :
    instructionObservation (subImm .sp .sp 320) s =
      ⟨s.pc, s.pc + 4#64, s.sp, s.sp - 320#64, []⟩ := by
  simp [instructionObservation, dataAccesses, subImm, Arm64.execInstWithSvc,
    Arm64.execAddSubImm, Arm64.evalAddSub, State.readReg, State.writeReg, State.writeReg64,
    State.advancePC]
  exact addWithCarry64_sub s.sp 320#64

private theorem args_events (s : State) :
    decodedEvents [mov .x19 .x0, mov .x20 .x1, mov .x0 .x19, addImm .x1 .sp 0] s =
      setupEvents s.sp s.pc 4 := by
  simp (config := {decide := true}) [decodedEvents, setupEvents, instructionObservation,
    dataAccesses, mov, addImm, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical,
    Arm64.execAddSubImm, Arm64.evalAddSub, State.readReg, State.writeReg,
    State.writeReg64, State.advancePC, BitVec.add_assoc]

theorem capture_observations (s : State) (aligned : s.spAligned = true)
    (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    decodedEvents capture s = captureEvents s.pc s.sp := by
  have shape : capture = saveCode 96#64 ++
      [subImm .sp .sp 320, mov .x19 .x0, mov .x20 .x1, mov .x0 .x19, addImm .x1 .sp 0] := by decide +kernel
  rw [shape, decodedEvents_append, save_code_events _ _ aligned frameAligned writable,
    enter_code _ _ aligned frameAligned writable]
  let entered := enteredState s 96#64
  let localState := execute (subImm .sp .sp 320) entered
  change frameEnterEvents s.pc s.sp 96#64 ++
    (instructionObservation (subImm .sp .sp 320) entered ::
      decodedEvents [mov .x19 .x0, mov .x20 .x1, mov .x0 .x19, addImm .x1 .sp 0] localState) = _
  have pos : entered.pc = s.pc + 28#64 := rfl
  have sp : entered.sp = s.sp - 96#64 := rfl
  have localPos : localState.pc = s.pc + 32#64 := by
    dsimp only [localState]
    rw [reserve_locals]
    change entered.pc + 4#64 = _
    rw [pos, BitVec.add_assoc]
    rfl
  have localSP : localState.sp = s.sp - 416#64 := by
    dsimp only [localState]
    rw [reserve_locals]
    change entered.sp - 320#64 = _
    rw [sp, BitVec.sub_sub]
    rfl
  rw [reserve_event, args_events, localPos, localSP, pos, sp]
  simp only [captureEvents, BitVec.add_assoc, BitVec.sub_sub, List.singleton_append, List.append_assoc]
  rfl

theorem capture_path {base : Address} {s : State} (pc : s.pc = base)
    (loaded : (imageAt base .main).CodeLoaded s.mem)
    (live : s.status = .Running) (aligned : s.spAligned = true)
    (frameAligned : (s.sp - 96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    LinkedExecution (imageAt base) s (captureEvents base s.sp) (runDecoded capture s) := by
  have stepPath := segment fragments.1 (by simpa using pc) loaded
    ((capture_effect s aligned frameAligned writable).live.trans live)
  rw [capture_observations s aligned frameAligned writable, pc] at stepPath
  exact stepPath

end Crypto.BlsSkToPk.ARM64
