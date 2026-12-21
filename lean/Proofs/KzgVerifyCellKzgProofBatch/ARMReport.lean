import Proofs.KzgVerifyCellKzgProofBatch.ARMWaiting

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Blocks

open Crypto.Kzg.BatchImages.ARM64 (reportShort report cellJump leave jump_effect)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def mark (small : Bool) (s : State) := runDecoded (code (failure small)) s
def reportLog (small : Bool) (s : State) := decodedEvents (code (failure small)) s

variable {c : Context} {s t : State} {small : Bool}

theorem reported (pc : t.pc = c.base + BitVec.ofNat 64 (offset (failure small))) :
    let u := mark small t
    u.pc = c.base + 1840#64 ∧ u.sp = t.sp ∧ u.mem = t.mem ∧ u.status = t.status := by
  cases small
  · change t.pc = c.base + 1880#64 at pc
    obtain ⟨_,pos,sp,mem,status⟩ := CountChecks.restore_effect t
    refine ⟨?_,sp,mem,status⟩
    change (CountChecks.restore t).pc = _
    rw [pos,pc]
    bv_omega
  · change t.pc = c.base + 1872#64 at pc
    change (runDecoded [cellJump] (report t)).pc = _ ∧ _
    have eq : mark true t = (report t).setPC ((report t).pc - 36#64) := jump_effect _
    refine ⟨?_,?_,?_,?_⟩
    · rw [jump_effect]
      change (report t).pc - 36#64 = _
      rw [(BatchImages.ARM64.report_effect t).2.1,pc]
      bv_omega
    all_goals rw [eq]; rfl

theorem reportSame (small : Bool) (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    reportLog small s = reportLog small t := by
  cases small <;> simp (config := {decide := true}) [reportLog,failure,code,CountChecks.errorOps,
    BatchImages.ARM64.Lengths.report,reportShort,cellJump,decodedEvents,instructionObservation,
    dataAccesses,execInstWithSvc,execMoveWide,State.advancePC,State.writeReg,State.writeReg64,
    State.setPC,pc,sp]

#print axioms reported
#print axioms reportSame
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Blocks
