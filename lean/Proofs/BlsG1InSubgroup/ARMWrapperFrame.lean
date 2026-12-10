import Proofs.BlsG1InSubgroup.ARMLinked
import Proofs.BlsG1Double.ARMResources

set_option maxRecDepth 16000
set_option maxHeartbeats 10000000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (callerEnter enter_caller run_append checkStraightLine checkStraightLine_permitted fragment_replay addImm)
open Crypto.HMACSHA256.ARM64 (decodedEvents frameMem enteredState restoreState restoreRegs restoreCode return_code restored_register savedRegister)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.ChaCha20.ARM64 (execute)

def wrapperCaptured (s : State) := runDecoded wrapperCapture s

structure Captured (s t : State) : Prop where
  stack : t.sp = s.sp-432#64
  input : t.readReg64 .x19 = s.readReg64 .x0
  output : t.readReg64 .x20 = s.readReg64 .x1
  memory : t.mem = frameMem s 96#64
  pc : t.pc = s.pc+40#64
  live : t.status = s.status

theorem wrapper_capture_effect (s : State) (aligned : s.spAligned = true)
    (frameAligned : (s.sp-96#64) &&& 15#64 = 0#64)
    (writable : ∀ i : Fin 12, s.mem.canWrite (s.sp-96#64+BitVec.ofNat 64 (8*(i.val : Nat))) 8 = true) :
    Captured s (wrapperCaptured s) := by
  change Captured s (runDecoded (callerEnter 336 ++ [mov .x19 .x0,mov .x20 .x1]) s)
  rw [run_append,enter_caller _ _ aligned frameAligned writable]
  constructor <;>
    simp (config := {decide := true}) [Crypto.Poly1305.ARM64.reserveLocals,enteredState,runDecoded,mov,
      Arm64.execInstWithSvc,Arm64.execLogicalShift,Arm64.evalLogical,Arm64.shiftVal,Arm64.shift64,
      State.readReg,State.readReg64,State.writeReg,State.writeReg64,State.setMem,State.setPC,
      State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write,BitVec.add_assoc,BitVec.sub_sub]

theorem wrapper_capture {base : Word} {s : State} (pc : s.pc = base)
    (loaded : (wrapperImageAt base .wrapper).CodeLoaded s.mem)
    (live : s.status = .Running) (facts : Captured s (wrapperCaptured s)) :
    LinkedExecution (wrapperImageAt base) s (decodedEvents wrapperCapture s) (wrapperCaptured s) := by
  have bytes : checkStraightLine wrapperProgram 0 wrapperCapture = true := by decide +kernel
  have site : s.pc = base+BitVec.ofNat 64 0 := by rw [pc]; simp
  obtain ⟨events,native⟩ := fragment_replay bytes site loaded (facts.live.trans live)
  exact native.decoded_events ▸ replay_linked (imageAt := wrapperImageAt base) (routine := .wrapper) native
    (checkStraightLine_permitted bytes)

private def wrapperRestore (s : State) := execute (addImm .sp .sp 336) s

private theorem release_setup (s : State) :
    (wrapperRestore s).sp = s.sp+336#64 ∧ (wrapperRestore s).mem = s.mem ∧
      (wrapperRestore s).status = s.status ∧ (wrapperRestore s).readReg64 .x0 = s.readReg64 .x0 := by
  simp [wrapperRestore,execute,addImm,Arm64.execInstWithSvc,Arm64.execAddSubImm,
    Arm64.evalAddSub,State.readReg,State.writeReg,State.readReg64,State.writeReg64,Arm64.RegFile.read,
    State.advancePC,addWithCarry64_add]

structure Released (s t : State) : Prop where
  pc : t.pc = s.mem.read64 (s.sp+344#64)
  stack : t.sp = s.sp+432#64
  memory : t.mem = s.mem
  live : t.status = .Running
  status : t.readReg64 .x0 = s.readReg64 .x0
  saved : ∀ i : Fin 12, t.readReg64 (savedRegister i.val) =
    s.mem.read64 (s.sp+336#64+BitVec.ofNat 64 (8*(i.val : Nat)))

theorem wrapper_release {base : Word} {s : State}
    (site : s.pc = base+500#64) (loaded : (wrapperImageAt base .wrapper).CodeLoaded s.mem)
    (live : s.status = .Running) (aligned : s.spAligned = true)
    (read : ∀ i : Fin 12, s.mem.canRead (s.sp+336#64+BitVec.ofNat 64 (8*(i.val : Nat))) 8 = true) :
    ∃ t, LinkedExecution (wrapperImageAt base) s (decodedEvents wrapperRelease s) t ∧ Released s t := by
  let ready := wrapperRestore s
  obtain ⟨sp,mem,status,zero⟩ := release_setup s
  have stack : ready.sp = s.sp+336#64 := sp
  have memory : ready.mem = s.mem := mem
  have preparedAligned : ready.spAligned = true := by
    change ((ready.sp &&& 15#64) == 0#64) = true
    rw [stack]
    apply beq_iff_eq.mpr
    rw [show 336#64 = -(-336#64) by decide,← BitVec.sub_eq_add_neg]
    exact BlsG1Double.ARM64.aligned_sub _ _ (beq_iff_eq.mp aligned) (by decide)
  have readFrame (i : Fin 12) : ready.mem.canRead (ready.sp+BitVec.ofNat 64 (8*(i.val : Nat))) 8 = true := by
    rw [stack,memory]; exact read i
  have expected : runDecoded wrapperRelease s = restoreState ready 96#64 := by
    change runDecoded (restoreCode 96#64) ready = _
    exact return_code ready 96#64 preparedAligned readFrame
  have finalLive : (runDecoded wrapperRelease s).status = .Running := by rw [expected]; exact status.trans live
  have decode : checkStraightLine wrapperProgram 500 wrapperRelease = true := by decide +kernel
  obtain ⟨events,native⟩ := fragment_replay decode site loaded finalLive
  refine ⟨_,native.decoded_events ▸ replay_linked (imageAt := wrapperImageAt base) (routine := .wrapper) native
    (checkStraightLine_permitted decode),⟨?_,?_,?_,finalLive,?_,?_⟩⟩
  · rw [expected]
    change ready.mem.read64 (ready.sp+8#64) = _
    rw [memory,stack,BitVec.add_assoc]
    rfl
  · rw [expected]
    change ready.sp+96#64 = _
    rw [stack,BitVec.add_assoc]
    rfl
  · rw [expected]
    exact mem
  · have restore_zero (t : State) : (restoreState t 96#64).readReg64 .x0 = t.readReg64 .x0 := by
      simp (config := {decide := true}) [restoreState,restoreRegs,State.readReg64,State.writeReg64,
        State.setPC,Arm64.RegFile.read,Arm64.RegFile.write]
    rw [expected,restore_zero]
    exact zero
  · intro i
    rw [expected,restored_register,memory,stack]

end Crypto.BlsG1InSubgroup.ARM64
