import Proofs.KzgVerifyBlobKzgProofBatch.RISCVRejectRestore
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVSuccessReturn

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Success
open Crypto.Baseline (Region Address Authority)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU)
open Initialize (frame)
variable {l : Caller.Layout} {entry : CPU} {env : Records.Context} {v : Input} {u t : CPU}

open Crypto.Poly1305.RISCV64 (frameSlotAddress savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlot_mem frameSlot_index)

theorem Returned.reloaded (ret : Returned u t)
    (atExit : u.reg 2 = (frame entry).child + 48#64) :
    Epilogue.Reload entry t := by
  obtain ⟨_,stackOut,pc,mem,regs⟩ := ret
  have pos : u.reg 2 - 48#64 = entry.reg 2 - 160#64 := by
    rw [atExit]
    change entry.reg 2 - 160#64 - 0#64 + 48#64 - 48#64 = _
    bv_omega
  have base : u.reg 2 - 48#64 + 48#64 = entry.reg 2 - 112#64 := by rw [pos]; bv_omega
  refine ⟨?_,?_,?_⟩
  · rw [stackOut,pos,BitVec.sub_add_cancel]
  · rw [pc,mem,base]
  · intro j
    have eq := regs _ (frameSlot_mem j)
    rw [savedOffset,frameSlot_index,BitVec.ofNat_add,← BitVec.add_assoc] at eq
    have first : u.reg 2 - 48#64 + BitVec.ofNat 64 48 = entry.reg 2 - 112#64 := base
    rw [first] at eq
    rw [mem]
    exact eq

#print axioms Returned.reloaded
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Success
