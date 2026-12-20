import Proofs.KzgVerifyBlobKzgProofBatch.ARMRejectRestore
import Proofs.KzgVerifyBlobKzgProofBatch.ARMSuccessReturn

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Success
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Initialize (frame)
variable {l : Caller.Layout} {entry : State} {env : Records.Context} {v : Input} {u t : State}

open Crypto.Kzg.BatchImages.ARM64 (frameBase)

theorem Returned.reloaded (ret : Returned u t)
    (atExit : u.sp = (frame entry).child) :
    Epilogue.Reload entry t := by
  obtain ⟨_,_,stackOut,pc,mem,regs⟩ := ret
  have base : frameBase .blob u = entry.sp - 96#64 := by
    change u.sp + 80#64 = entry.sp - 96#64
    rw [atExit]
    change entry.sp - 176#64 - 0#64 + 80#64 = _
    bv_omega
  refine ⟨?_,?_,?_⟩
  · rw [stackOut,base,BitVec.sub_add_cancel]
  · rw [pc,mem,base]
  · intro j
    rw [regs,mem,base]

#print axioms Returned.reloaded
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Success
