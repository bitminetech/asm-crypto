import Proofs.BlsG2Mul.ARMStart
import Proofs.BlsG2Mul.ARMReturnReplay

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000

namespace Crypto.BlsG2Mul.ARM64
open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (callerLeave)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_length read64_eq_of_cells savedRegister writeWords_word)
open Crypto.ARM64.Imported (caller_region_read caller_region_contains_offset runDecoded)
open Crypto.BlsG1Double.ARM64 (ReturnFacts)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.BlsG2Add.ARM64 (keepPlatform)

variable {base : Word} {c d : Invocation base} {s t : State}

def cleared (s : State) := runDecoded zeroStatus s
def leaveEvents (s : State) := decodedEvents zeroStatus s ++ decodedEvents (callerLeave 576) (cleared s)
def finalState (s : State) := returned (cleared s)

structure Restore (c : Invocation base) (s : State) : Prop where
  aligned : ((s.sp+576#64) &&& 15#64 == 0#64) = true
  readable : ∀ i : Fin 12, s.mem.canRead (s.sp+576#64+BitVec.ofNat 64 (8 * i.val)) 8 = true
  slots : ∀ i : Fin 12, s.mem.read64 (s.sp+576#64+BitVec.ofNat 64 (8 * i.val)) =
    c.cpu.readReg64 (savedRegister i.val)

theorem Active.restore (a : Active c s) : Restore c (cleared s) := by
  obtain ⟨_,sp,mem,_,_⟩ := zero_status_effect s
  have p : (cleared s).sp+576#64 = c.cpu.sp-96#64 := by
    rw [cleared,sp,a.sp,work]
    bv_omega
  have m : (cleared s).mem = s.mem := mem
  constructor
  · rw [p,c.frame_aligned]; rfl
  · intro i
    rw [m,p,← saved_base]
    exact a.context.readable _ _ (caller_region_read _ _ c.saved_valid (fun p hit =>
      c.readStack p (c.saved_inside p hit)) _ _ (by change _ ≤ 96; omega))
  · intro i
    rw [m,p]
    have same : s.mem.read64 (c.cpu.sp-96#64+BitVec.ofNat 64 (8 * i.val)) =
        (Crypto.HMACSHA256.ARM64.frameMem c.cpu 96#64).read64 (c.cpu.sp-96#64+BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro j
      rw [BitVec.add_assoc,← BitVec.ofNat_add,← saved_base]
      exact a.slots _ (caller_region_contains_offset _ c.saved_valid _ (by change _ < 96; omega))
    rw [same]
    exact writeWords_word c.cpu.mem (c.cpu.sp-96#64)
      (fun n => c.cpu.readReg64 (savedRegister n)) 12 i.val i.isLt (by decide)

structure Left (c : Invocation base) (s : State) : Prop where
  path : LinkedExecution base s (leaveEvents s) (finalState s)
  platform : Platform s (finalState s)
  caller : ReturnFacts c.cpu (finalState s)
  status : (finalState s).readReg64 .x0 = 0#64
  mem : (finalState s).mem = s.mem

theorem Active.leave (a : Active c s) (pc : s.pc = base+540#64) : Left c s := by
  have h := a.restore
  obtain ⟨status,sp,mem,live,next⟩ := zero_status_effect s
  have l : (cleared s).status = .Running := live.trans a.live
  have stack : (cleared s).sp = c.cpu.sp-672#64 := sp.trans a.sp
  have path := fragment (base := base) zero_status_code pc (a.images .wrapper) l
  have site : (cleared s).pc = base+544#64 := next.trans (by rw [pc,BitVec.add_assoc]; rfl)
  have tail := return_replay site (path.keeps_code (a.images .wrapper)) stack l h.aligned h.readable h.slots
  obtain ⟨caller,kept⟩ := return_effect stack l h.aligned h.readable h.slots
  have front := decoded_register_frame keepPlatform zeroStatus s (by decide +kernel)
  have back := decoded_register_frame keepPlatform (callerLeave 576) (cleared s) (by decide +kernel)
  exact ⟨path.append tail,front.trans back,caller,(return_status _).trans status,kept.trans mem⟩

theorem leave_length (s : State) : (leaveEvents s).length = 9 := by
  simp only [leaveEvents,List.length_append,decodedEvents_length]
  rfl

theorem leave_events (a : Active c s) (b : Active d t) (pc : s.pc = t.pc) (same : Same c.cpu d.cpu) :
    leaveEvents s = leaveEvents t := by
  have sp := a.stack_eq b same
  have head : decodedEvents zeroStatus s = decodedEvents zeroStatus t := by
    simp (config := {decide := true}) [decodedEvents,zeroStatus,Crypto.ARM64.Imported.instructionObservation,
      Crypto.ARM64.Imported.dataAccesses,Arm64.execInstWithSvc,Arm64.execMoveWide,Arm64.State.writeReg64,
      Arm64.State.writeReg,Arm64.State.advancePC,pc,sp]
  obtain ⟨_,spS,_,_,pcS⟩ := zero_status_effect s
  obtain ⟨_,spT,_,_,pcT⟩ := zero_status_effect t
  refine congrArg₂ (· ++ ·) head (return_public (s := cleared s) (t := cleared t)
    (pcS.trans ((congrArg (·+4#64) pc).trans pcT.symm)) (spS.trans (sp.trans spT.symm))
    (c.cpu.readReg64 .lr) a.restore.aligned b.restore.aligned a.restore.readable b.restore.readable
    (a.restore.slots 1) ?_)
  exact (b.restore.slots 1).trans same.link.symm

#print axioms Active.leave
#print axioms leave_events
end Crypto.BlsG2Mul.ARM64
