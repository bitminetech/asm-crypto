import Proofs.KzgVerifyBlobKzgProofBatch.ARMReject
import Proofs.HMACSHA256.ARM64FrameTrace

set_option autoImplicit false
set_option maxRecDepth 45000
set_option maxHeartbeats 8000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (leave frameBase)
open Crypto.Poly1305.ARM64 (callerLeave releaseLocals release_locals addImm)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append restore_code_events frameReturnEvents)

def Readable (s : State) :=
  ((frameBase .blob s &&& 15#64) == 0#64) = true ∧
  ∀ i : Fin 12, s.mem.canRead (frameBase .blob s + BitVec.ofNat 64 (8 * i.val)) 8 = true

theorem return_events (s : State) (read : Readable s) :
    decodedEvents (leave .blob) s =
      ⟨s.pc,s.pc+4#64,s.sp,frameBase .blob s,[]⟩ ::
      frameReturnEvents (s.pc+4#64) (frameBase .blob s) 96#64
        (s.mem.read64 (frameBase .blob s + 8#64)) := by
  change decodedEvents (callerLeave 80) s = _
  let next := releaseLocals s 80
  have restore := restore_code_events next 96#64 read.1 read.2
  change instructionObservation (addImm .sp .sp 80) s ::
    decodedEvents _ (Crypto.ChaCha20.ARM64.execute (addImm .sp .sp 80) s) = _
  rw [release_locals,restore]
  have ev : instructionObservation (addImm .sp .sp 80) s =
      ⟨s.pc,s.pc+4#64,s.sp,frameBase .blob s,[]⟩ := by
    unfold instructionObservation
    rw [show execInstWithSvc noSyscalls (addImm .sp .sp 80) s = next from release_locals s 80]
    rfl
  rw [ev]
  rfl

theorem same_trace (k : Check) (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (rs : s.readReg64 .x0 = k.raw) (rt : t.readReg64 .x0 = k.raw)
    (ls : Readable s) (lt : Readable t)
    (ret : s.mem.read64 (frameBase .blob s + 8#64) = t.mem.read64 (frameBase .blob t + 8#64)) :
    log k s = log k t := by
  let a := runDecoded (test k) s
  let b := runDecoded (test k) t
  have here : a.pc = b.pc := by simp only [a,b,gate,State.setPC,pc,rs,rt]
  have stack : a.sp = b.sp := by unfold a b; rw [gate,gate]; exact sp
  have rep : decodedEvents (report k) a = decodedEvents (report k) b := by
    cases k <;> simp [report,decodedEvents,instructionObservation,execInstWithSvc,execMoveWide,
      State.writeReg,State.writeReg64,State.advancePC,here,stack,dataAccesses]
  have next : (runDecoded (report k) a).pc = (runDecoded (report k) b).pc := by
    cases k
    case parse => exact here
    all_goals exact congrArg (· + 4#64) here
  have aeq : (runDecoded (report k) a).mem = s.mem ∧ (runDecoded (report k) a).sp = s.sp := by
    unfold a; rw [gate]; cases k <;> exact ⟨rfl,rfl⟩
  have beq : (runDecoded (report k) b).mem = t.mem ∧ (runDecoded (report k) b).sp = t.sp := by
    unfold b; rw [gate]; cases k <;> exact ⟨rfl,rfl⟩
  have ra : Readable (runDecoded (report k) a) := by simp only [Readable,frameBase,aeq.1,aeq.2]; exact ls
  have rb : Readable (runDecoded (report k) b) := by simp only [Readable,frameBase,beq.1,beq.2]; exact lt
  have gates : decodedEvents (test k) s = decodedEvents (test k) t := by
    rw [gate_log,gate_log,pc,sp,here]
  unfold log exitOps
  rw [gates,decodedEvents_append,decodedEvents_append,rep,return_events _ ra,return_events _ rb,next]
  simp only [frameBase,aeq.1,aeq.2,beq.1,beq.2,sp] at ret ⊢
  rw [ret]

#print axioms return_events
#print axioms same_trace
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject
