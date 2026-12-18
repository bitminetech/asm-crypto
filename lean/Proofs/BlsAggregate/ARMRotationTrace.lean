import Proofs.BlsAggregate.ARMRound

set_option maxRecDepth 21000
set_option maxHeartbeats 3200000
namespace Crypto.BlsAggregate.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.Poly1305.ARM64 (run_append)
open Arm64
open Crypto.ARM64.Imported (instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)

theorem back_event (s : State) (d : BitVec 64) :
    decodedEvents [.bCond .NE d] s =
      [⟨s.pc,s.pc + (if s.pstate.z then 4#64 else d),s.sp,s.sp,[]⟩] := by
  cases h : s.pstate.z <;> simp [decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,
    ConditionHolds,h,State.advancePC,State.setPC]

theorem iterate_public (s t : State) (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (count : s.readReg64 .x22 = t.readReg64 .x22) :
    decodedEvents iterate s = decodedEvents iterate t ∧ (decodedEvents iterate s).length = 3 := by
  obtain ⟨_,_,_,_,_,_,a,b,_,c⟩ := advance_effect s
  obtain ⟨_,_,_,_,_,_,d,e,_,f⟩ := advance_effect t
  have prefixEq : decodedEvents advance s = decodedEvents advance t := by
    simp [advance,Crypto.Poly1305.ARM64.addImm,decodedEvents,instructionObservation,dataAccesses,
      Arm64.execInstWithSvc,Arm64.execAddSubImm,Arm64.evalAddSub,State.writeReg,State.writeReg64,
      State.setPState,State.advancePC,pc,sp]
  rw [iterate_bytes,decodedEvents_append,decodedEvents_append,back_event,back_event,a,b,c,d,e,f,
    prefixEq,pc,sp,count]
  exact ⟨rfl,rfl⟩

def rotationTrace (s : State) := decodedEvents exchange s ++ decodedEvents iterate (runDecoded exchange s)

theorem rotation_public (s t : State) (pc : s.pc = t.pc)
    (sp : s.sp = t.sp) (count : s.readReg64 .x22 = t.readReg64 .x22)
    : rotationTrace s = rotationTrace t ∧ (rotationTrace s).length = 6 := by
  obtain ⟨_,_,ns,_,_,ss,_,_,ps⟩ := exchange_effect s
  obtain ⟨_,_,nt,_,_,st,_,_,pt⟩ := exchange_effect t
  obtain ⟨eq,len⟩ := iterate_public (runDecoded exchange s) (runDecoded exchange t)
    (by rw [ps,pt,pc]) (by rw [ss,st,sp]) (by rw [ns,nt,count])
  unfold rotationTrace
  refine ⟨?_,?_⟩
  · rw [eq,exchange_events,exchange_events,pc,sp]
  · rw [List.length_append,len,exchange_events];rfl

#print axioms back_event
#print axioms iterate_public
#print axioms rotation_public

end Crypto.BlsAggregate.ARM64
