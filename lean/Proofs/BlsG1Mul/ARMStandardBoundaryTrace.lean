import Proofs.BlsG1Mul.ARMStandardEntryReadyPair
import Proofs.BlsG1Mul.ARMStandardReturnReplay
import Proofs.AES128CTR.ARM64TraceFrames

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000
namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents enteredState)
open Crypto.Poly1305.ARM64 (callerEnter callerLeave enter_caller reserveLocals)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.AES128CTR.ARM64 (ctr_frame_enter_events ctr_frame_leave_events)

theorem capture_public {s t : State} (pc : s.pc = t.pc) (stack : s.sp = t.sp)
    (alignS : s.spAligned = true) (alignT : t.spAligned = true)
    (frameS : (s.sp-96#64) &&& 15#64 = 0#64) (frameT : (t.sp-96#64) &&& 15#64 = 0#64)
    (writeS : ∀ i : Fin 12, s.mem.canWrite (s.sp-96#64+BitVec.ofNat 64 (8 * (i.val : Nat))) 8 = true)
    (writeT : ∀ i : Fin 12, t.mem.canWrite (t.sp-96#64+BitVec.ofNat 64 (8 * (i.val : Nat))) 8 = true) :
    decodedEvents capture s = decodedEvents capture t := by
  have frontS := ctr_frame_enter_events s 432 alignS frameS writeS
  have frontT := ctr_frame_enter_events t 432 alignT frameT writeT
  have enterS := enter_caller s 432 alignS frameS writeS
  have enterT := enter_caller t 432 alignT frameT writeT
  unfold capture
  rw [Crypto.HMACSHA256.ARM64.decodedEvents_append,Crypto.HMACSHA256.ARM64.decodedEvents_append,
    frontS,frontT,enterS,enterT]
  simp (config := {decide := true}) [Crypto.AES128CTR.ARM64.ctrFrameEnterEvents,pc,stack,
    decodedEvents,instructionObservation,dataAccesses,runDecoded,mov,execInstWithSvc,execLogicalShift,
    evalLogical,shiftVal,shift64,State.readReg,State.readReg64,State.writeReg,State.writeReg64,
    State.advancePC,RegFile.read,RegFile.write,reserveLocals,enteredState,BitVec.add_assoc]

theorem return_public {s t : State} (pc : s.pc = t.pc) (stack : s.sp = t.sp) (link : Word)
    (alignedS : ((s.sp+432#64) &&& 15#64 == 0#64) = true)
    (alignedT : ((t.sp+432#64) &&& 15#64 == 0#64) = true)
    (readS : ∀ i : Fin 12, s.mem.canRead (s.sp+432#64+BitVec.ofNat 64 (8 * (i.val : Nat))) 8 = true)
    (readT : ∀ i : Fin 12, t.mem.canRead (t.sp+432#64+BitVec.ofNat 64 (8 * (i.val : Nat))) 8 = true)
    (linkS : s.mem.read64 (s.sp+432#64+8#64) = link)
    (linkT : t.mem.read64 (t.sp+432#64+8#64) = link) :
    decodedEvents (callerLeave 432) s = decodedEvents (callerLeave 432) t := by
  rw [ctr_frame_leave_events s 432 link alignedS readS linkS,
    ctr_frame_leave_events t 432 link alignedT readT linkT,pc,stack]

#print axioms capture_public
#print axioms return_public
end Crypto.BlsG1Mul.ARM64.Standard
