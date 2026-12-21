import Proofs.KzgRecoverCellsAndKzgProofs.ARMExitTrace

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Gate (errorOps)
open Crypto.Kzg.BatchImages.ARM64 (leave)
open Crypto.Kzg.BatchImages.ARM64.Lengths (report)
open private Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Gate.info from Proofs.KzgRecoverCellsAndKzgProofs.ARMReject
variable {base : Address} {s t : State} {r : Route}

theorem reportSame (bad : r ≠ .proceed) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (errorOps r) s = decodedEvents (errorOps r) t := by
  cases r
  case proceed => exact (bad rfl).elim
  all_goals simp (config := {decide := true}) [errorOps,Range.status,report,decodedEvents,instructionObservation,
    dataAccesses,execInstWithSvc,execMoveWide,State.advancePC,State.writeReg,State.writeReg64,pc,sp]

theorem exitSame (bad : r ≠ .proceed)
    (left : s.pc = base + Gate.offset r) (right : t.pc = base + Gate.offset r)
    (sp : s.sp = t.sp)
    (ls : ExitTrace.Readable s) (lt : ExitTrace.Readable t)
    (ret : s.mem.read64 (s.sp + 8#64) = t.mem.read64 (t.sp + 8#64)) :
    exitLog r s = exitLog r t := by
  rw [exitLog,exitLog,reportSame bad (left.trans right.symm) sp]
  obtain ⟨a,_,b,c,_⟩ := Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Gate.info s r bad
  obtain ⟨d,_,e,f,_⟩ := Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Gate.info t r bad
  have read (s : State) (h : ExitTrace.Readable s) : ExitTrace.Readable (marked r s) := by
    obtain ⟨_,_,m,z,_⟩ := Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Gate.info s r bad
    unfold ExitTrace.Readable BatchImages.ARM64.frameBase marked
    rw [m,z]
    exact h
  rw [ExitTrace.return_events _ (read s ls),ExitTrace.return_events _ (read t lt)]
  unfold marked
  rw [a,d,b,e,c,f,left,right,ret,sp]

#print axioms reportSame
#print axioms exitSame
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
