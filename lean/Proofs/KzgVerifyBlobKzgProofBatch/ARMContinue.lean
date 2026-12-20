import Proofs.KzgVerifyBlobKzgProofBatch.ARMFailurePath
import Proofs.KzgVerifyBlobKzgProofBatch.ARMParsePair
import Proofs.KzgVerifyBlobKzgProofBatch.ARMCalcTrace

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

def nextPC : Check → Nat
  | .commitment => 252
  | .parse => Calculate.offset false
  | .proof => (armSite .validate).backOffset

theorem passed {p : Placement} (profile : p ∈ arm64ShaCalls) (k : Check) (s : State)
    (base : BitVec 64) (pc : s.pc = base + BitVec.ofNat 64 (armFailure k).pc)
    (loaded : (Calls.program p base).CodeLoaded s.mem) (live : s.status = .Running)
    (ok : s.readReg64 .x0 = 0) :
    LinkedExecution (fun _ : Unit => Calls.program p base) s
      [⟨s.pc,base + BitVec.ofNat 64 (nextPC k),s.sp,s.sp,[]⟩]
      (s.setPC (base + BitVec.ofNat 64 (nextPC k))) := by
  have run := PointArgs.sequence (placed k profile).1 pc loaded (by rw [gate];exact live)
  have eq : runDecoded (test k) s = s.setPC (base + BitVec.ofNat 64 (nextPC k)) := by
    rw [gate,ok,if_pos rfl,pc,BitVec.add_assoc]
    cases k <;> rfl
  rw [gate_log,eq] at run
  exact run

#print axioms passed
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Reject
