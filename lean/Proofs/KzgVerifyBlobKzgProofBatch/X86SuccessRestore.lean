import Proofs.KzgVerifyBlobKzgProofBatch.X86RejectRestore
import Proofs.KzgVerifyBlobKzgProofBatch.X86SuccessReturn

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Success
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86
open Initialize (frame)
variable {l : Caller.Layout} {entry : Cpu} {env : Records.Context} {v : Input} {u t : Cpu}

open Crypto.X86_64 (savedReg)

theorem Returned.reloaded (ret : Returned u t)
    (atExit : u.regs.get .rsp = (frame entry).child + 8#64) :
    Epilogue.Reload entry t := by
  obtain ⟨_,_,_,stackOut,pc,mem,regs⟩ := ret
  have base : u.regs.get .rsp + 104#64 = entry.regs.get .rsp - 48#64 := by
    rw [atExit]
    change entry.regs.get .rsp - 152#64 - 8#64 + 8#64 + 104#64 = _
    bv_omega
  refine ⟨?_,?_,?_⟩
  · rw [stackOut,base]
    bv_omega
  · rw [pc,mem,base,BitVec.sub_add_cancel]
  · intro j
    rw [regs,mem,base]

#print axioms Returned.reloaded
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Success
