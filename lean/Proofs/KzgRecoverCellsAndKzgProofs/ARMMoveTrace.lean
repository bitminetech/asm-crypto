import Proofs.KzgRecoverCellsAndKzgProofs.ARMMoveCursor

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Move
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem same_trace (a : Site) (s t : State) (h : Permit a s) (g : Permit a t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (src : source a s = source a t) (dst : dest a s = dest a t)
    (count : left a s = left a t) :
    decodedEvents (iteration a) s = decodedEvents (iteration a) t := by
  obtain ⟨r,d,w,f⟩ := h
  obtain ⟨r',d',w',f'⟩ := g
  rw [src] at r d
  rw [dst] at w f
  cases a
  all_goals simp (config := {decide := true}) [source,dest,left,State.readReg64,RegFile.read]
    at r d w f r' d' w' f' src dst count
  all_goals simp (config := {decide := true}) [iteration,decodedEvents,instructionObservation,
    dataAccesses,execStp,execLdp,State.setMem,Memory.writeSized,r,d,w,f,r',d',w',f',
    execInstWithSvc,execAddSubImm,evalAddSub,ConditionHolds,State.setPState,State.setPC,
    evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,
    Memory.readSized,State.writeReg,State.readReg,State.readReg64,State.writeReg64,State.advancePC,
    RegFile.read,RegFile.write,BitVec.add_assoc,pc,sp,src,dst,count]
  all_goals split <;> constructor <;> rfl

#print axioms same_trace
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Move
