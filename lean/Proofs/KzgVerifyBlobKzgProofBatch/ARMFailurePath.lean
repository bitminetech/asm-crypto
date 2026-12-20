import Proofs.KzgVerifyBlobKzgProofBatch.ARMPlaced
import Proofs.KzgVerifyBlobKzgProofBatch.ARMRejectTrace

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 62000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.BatchImages.ARM64 (leave leave_effect frameBase)
open Crypto.HMACSHA256.ARM64 (decodedEvents savedRegister)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine run_append)

open Crypto.ARM64.Linked (LinkedExecution)

open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
theorem rejected_placed {p : Placement} {k : Check} {v : Input} {i : Nat} {a : Batch} (fail : Failed v i a k)
    (profile : p ∈ arm64ShaCalls) (base : BitVec 64) (s : State) (pc : s.pc = base + BitVec.ofNat 64 (armFailure k).pc)
    (code : (Calls.program p base).CodeLoaded s.mem) (live : s.status = .Running)
    (raw : s.readReg64 .x0 = k.raw)
    (align : ((frameBase .blob s &&& 15#64) == 0#64) = true)
    (read : ∀ j : Fin 12, s.mem.canRead (frameBase .blob s + BitVec.ofNat 64 (8 * j.val)) 8 = true) :
    let t := out k s
    LinkedExecution (fun _ : Unit => Calls.program p base) s (log k s) t ∧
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
  · exact (PointArgs.sequence (placed k profile).1 pc code (by rw [gate]; exact live)).append
      (PointArgs.sequence (placed k profile).2 atExit (by rw [gate]; exact code)
        (show (out k s).status = .Running by rw [eq]; exact endRun.2.1))
  · rw [eq,endRun.1]
    exact ⟨fail.answer,endRun.2⟩


#print axioms rejected_placed
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject
