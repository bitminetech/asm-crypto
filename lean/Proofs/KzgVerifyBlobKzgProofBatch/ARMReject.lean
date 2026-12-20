import Proofs.KzgVerifyBlobKzgProofBatch.ARMCompact
import Proofs.KzgVerifyBlobKzgProofBatch.Failure
import Proofs.KzgBatchImages.ARMReturn

set_option autoImplicit false
set_option maxRecDepth 62000
set_option maxHeartbeats 42000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect frameBase)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine run_append)

def test (k : Check) : List Instr := [.cbz .W64 true .x0 (armFailure k).delta]
def report : Check → List Instr
  | .parse => []
  | .commitment => [.moveWide .W64 .MOVZ .x0 13 0]
  | .proof => [.moveWide .W64 .MOVZ .x0 14 0]

def exitOps (k : Check) := report k ++ leave .blob

theorem checked (k : Check) :
    checkStraightLine image (armFailure k).pc (test k) = true ∧
    checkStraightLine image (armFailure k).fail (exitOps k) = true := by
  rw [compact_image]
  cases k <;> decide +kernel

theorem gate (k : Check) (s : State) :
    runDecoded (test k) s = s.setPC (s.pc +
      if s.readReg64 .x0 = 0 then 4#64 else (armFailure k).delta) := by
  simp (config := {decide := true}) [test,runDecoded,execInstWithSvc,State.readReg,
    State.advancePC,State.setPC]
  split <;> rfl

theorem gate_log (k : Check) (s : State) :
    decodedEvents (test k) s = [⟨s.pc,(runDecoded (test k) s).pc,s.sp,s.sp,[]⟩] := by
  simp [test,runDecoded,decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,
    State.advancePC,State.setPC]
  split <;> rfl

theorem reported (k : Check) (s : State) (raw : s.readReg64 .x0 = k.raw) :
    let u := runDecoded (report k) s
    u.readReg64 .x0 = k.code ∧ u.status = s.status ∧ u.mem = s.mem ∧ u.sp = s.sp := by
  cases k
  case parse => exact ⟨raw,rfl,rfl,rfl⟩
  all_goals simp (config := {decide := true}) [report,Check.code,runDecoded,execInstWithSvc,
    execMoveWide,State.writeReg,State.writeReg64,State.readReg64,State.advancePC,RegFile.read,RegFile.write]

def out (k : Check) (s : State) := runDecoded (exitOps k) (runDecoded (test k) s)
def log (k : Check) (s : State) := decodedEvents (test k) s ++
  decodedEvents (exitOps k) (runDecoded (test k) s)

theorem rejected {k : Check} {v : Input} {i : Nat} {a : Batch} (fail : Failed v i a k)
    (base : BitVec 64) (s : State) (pc : s.pc = base + BitVec.ofNat 64 (armFailure k).pc)
    (code : (image base).CodeLoaded s.mem) (live : s.status = .Running)
    (raw : s.readReg64 .x0 = k.raw)
    (align : ((frameBase .blob s &&& 15#64) == 0#64) = true)
    (read : ∀ j : Fin 12, s.mem.canRead (frameBase .blob s + BitVec.ofNat 64 (8 * j.val)) 8 = true) :
    let t := out k s
    Replay (image base) s (test k ++ exitOps k) (log k s) t ∧
    reference v = (t.readReg64 .x0,none) ∧ t.status = .Running ∧
    t.sp = frameBase .blob s + 96#64 ∧ t.pc = s.mem.read64 (frameBase .blob s + 8#64) ∧
    t.mem = s.mem ∧ ∀ j : Fin 12, t.readReg64 (savedRegister j.val) =
      s.mem.read64 (frameBase .blob s + BitVec.ofNat 64 (8 * j.val)) := by
  let u := runDecoded (test k) s
  let w := runDecoded (report k) u
  have atExit : u.pc = base + BitVec.ofNat 64 (armFailure k).fail := by
    rw [show u = _ from gate k s,raw,if_neg k.nonzero.1]
    simp only [State.setPC,pc,BitVec.add_assoc]
    cases k <;> rfl
  have spec := reported k u (by unfold u; rw [gate]; exact raw)
  obtain ⟨value,alive,mem,sp⟩ := spec
  have same : w.mem = s.mem := mem.trans (by unfold u; rw [gate]; rfl)
  have stack : frameBase .blob w = frameBase .blob s := by
    change w.sp + _ = s.sp + _
    rw [show w.sp = s.sp from sp.trans (by unfold u; rw [gate]; rfl)]
  have endRun := leave_effect .blob w (by rwa [stack]) (by rw [same,stack]; exact read)
  rw [same,stack,value,alive,show u.status = s.status by unfold u; rw [gate]; rfl,live] at endRun
  have eq : out k s = runDecoded (leave .blob) w := by
    unfold out exitOps
    rw [run_append]
  dsimp only
  refine ⟨?_,?_⟩
  · exact (replay (checked k).1 pc code (by rw [gate]; exact live)).append
      (replay (checked k).2 atExit (by rw [gate]; exact code)
        (show (out k s).status = .Running by rw [eq]; exact endRun.2.1))
  · rw [eq,endRun.1]
    exact ⟨fail.answer,endRun.2⟩

#print axioms checked
#print axioms gate
#print axioms gate_log
#print axioms reported
#print axioms rejected
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject
