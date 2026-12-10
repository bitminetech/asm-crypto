import Proofs.BlsG1InSubgroup.ARMWrapperFrame
import Proofs.BlsG1Double.ARMSelectTrace

set_option maxRecDepth 12000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append saveCode enteredState enter_code frameEnterEvents save_code_events
   restoreCode restore_code_events frameReturnEvents)
open Crypto.BlsG1Double.ARM64 (observation)
open Crypto.X25519.Mul.ARM64 (mov)

private theorem reserve_wrapper_event (s : State) :
    instructionObservation (.addSubImm .W64 .SUB .sp .sp 336 false) s =
      ⟨s.pc,s.pc+4#64,s.sp,s.sp-336#64,[]⟩ := by
  simp [instructionObservation,dataAccesses,Arm64.execInstWithSvc,Arm64.execAddSubImm,Arm64.evalAddSub,
    State.readReg,State.writeReg,State.writeReg64,State.advancePC]
  exact addWithCarry64_sub s.sp 336#64

private theorem wrapper_argument_events (s : State) :
    decodedEvents [mov .x19 .x0,mov .x20 .x1] s =
      [observation s.pc s.sp [],observation (s.pc+4#64) s.sp []] := by
  simp [observation,decodedEvents,instructionObservation,dataAccesses,mov,
    Arm64.execInstWithSvc,Arm64.execLogicalShift,Arm64.evalLogical,State.readReg,State.writeReg,
    State.writeReg64,State.advancePC,BitVec.add_assoc]

def wrapperCaptureEvents (pc sp : Word) : List InstructionObservation :=
  frameEnterEvents pc sp 96#64 ++
    [⟨pc+28#64,pc+32#64,sp-96#64,sp-432#64,[]⟩,
      observation (pc+32#64) (sp-432#64) [],observation (pc+36#64) (sp-432#64) []]

theorem wrapper_capture_observations (s : State) (aligned : s.spAligned = true)
    (frameAligned : (s.sp-96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (s.sp-96#64+BitVec.ofNat 64 (8 * (i.val : Nat))) 8 = true) :
    decodedEvents wrapperCapture s = wrapperCaptureEvents s.pc s.sp := by
  have code : wrapperCapture = saveCode 96#64 ++
      [.addSubImm .W64 .SUB .sp .sp 336 false,mov .x19 .x0,mov .x20 .x1] := rfl
  rw [code,decodedEvents_append,save_code_events _ _ aligned frameAligned writable,
    enter_code _ _ aligned frameAligned writable]
  let q := enteredState s 96#64
  let v := execute (.addSubImm .W64 .SUB .sp .sp 336 false) q
  change frameEnterEvents s.pc s.sp 96#64 ++
    (instructionObservation (.addSubImm .W64 .SUB .sp .sp 336 false) q ::
      decodedEvents [mov .x19 .x0,mov .x20 .x1] v) = _
  have beforePC : q.pc = s.pc+28#64 := rfl
  have beforeSP : q.sp = s.sp-96#64 := rfl
  have afterPC : v.pc = s.pc+32#64 := by
    change q.pc+4#64 = _
    rw [beforePC,BitVec.add_assoc]; rfl
  have afterSP : v.sp = s.sp-432#64 := by
    rw [show v.sp = q.sp-336#64 by
      exact congrArg InstructionObservation.nextSP (reserve_wrapper_event q),beforeSP,BitVec.sub_sub]
    rfl
  rw [reserve_wrapper_event,wrapper_argument_events,afterPC,afterSP,beforePC,beforeSP,wrapperCaptureEvents]
  simp only [BitVec.sub_sub,BitVec.add_assoc,show 28#64+4#64 = 32#64 by rfl,
    show 32#64+4#64 = 36#64 by rfl,show 96#64+336#64 = 432#64 by rfl]

theorem wrapper_release_observations (s : State)
    (initialAligned : s.spAligned = true)
    (read : ∀ i : Fin 12, s.mem.canRead (s.sp+336#64+BitVec.ofNat 64 (8 * (i.val : Nat))) 8 = true) :
    decodedEvents wrapperRelease s =
      ⟨s.pc,s.pc+4#64,s.sp,s.sp+336#64,[]⟩ ::
        frameReturnEvents (s.pc+4#64) (s.sp+336#64) 96#64 (s.mem.read64 (s.sp+344#64)) := by
  let a := execute (addImm .sp .sp 336) s
  have sp : a.sp = s.sp+336#64 := by
    simp [a,execute,addImm,Arm64.execInstWithSvc,Arm64.execAddSubImm,Arm64.evalAddSub,
      State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,addWithCarry64_add]
  have mem : a.mem = s.mem := rfl
  have aligned : a.spAligned = true := by
    change ((a.sp &&& 15#64) == 0#64) = true
    rw [sp]
    apply beq_iff_eq.mpr
    rw [show 336#64 = -(-336#64) by decide,← BitVec.sub_eq_add_neg]
    exact BlsG1Double.ARM64.aligned_sub _ _ (beq_iff_eq.mp initialAligned) (by decide)
  have readable (i : Fin 12) : a.mem.canRead (a.sp+BitVec.ofNat 64 (8 * (i.val : Nat))) 8 = true := by
    rw [show a.mem = s.mem from mem,show a.sp = s.sp+336#64 from sp]
    exact read i
  have head : instructionObservation (addImm .sp .sp 336) s =
      ⟨s.pc,s.pc+4#64,s.sp,s.sp+336#64,[]⟩ := by
    simp [instructionObservation,dataAccesses,addImm,Arm64.execInstWithSvc,Arm64.execAddSubImm,
      Arm64.evalAddSub,State.readReg,State.writeReg,State.writeReg64,State.advancePC,addWithCarry64_add]
  change instructionObservation (addImm .sp .sp 336) s :: decodedEvents (restoreCode 96#64) a = _
  have pc : a.pc = s.pc+4#64 := rfl
  rw [head,restore_code_events _ _ aligned readable,pc,show a.sp = _ from sp,
    show a.mem = _ from mem,BitVec.add_assoc]
  rfl

end Crypto.BlsG1InSubgroup.ARM64
