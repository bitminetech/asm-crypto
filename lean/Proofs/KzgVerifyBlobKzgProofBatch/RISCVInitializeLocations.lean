import Proofs.KzgVerifyBlobKzgProofBatch.RISCVInitializeFrame

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize
open Crypto.KzgVerifyBlobKzgProofBatch.Image

open Crypto.RISCV64 (CPU Addr Access Instruction)
open Crypto.Poly1305.RISCV64 (Op execute CodeGrants frameSlotAddress execute_append)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.Kzg.BatchImages.RISCV64 (leave leave_effect)
open Crypto.BlsXmd.RISCV64 (br ins lift li)
open Crypto.AES128CTR.RISCV64 (DataGrants observations)
open PointArgs (Path)

open Dispatch (Placement)

open Reject (lower)

open Records (Context Events)


attribute [local irreducible] loadedArgs scaled stored cpu

variable {ctx : Context} {s t : CPU}


theorem Start.keyColumn (h : Start ctx s) :
    (cpu s).reg 25 = (scaled s).reg 25 := by
  exact h.finish.2.2.1.trans h.slots.2.2.2.2.1

theorem Start.proofColumn (h : Start ctx s) :
    (cpu s).reg 26 = (scaled s).reg 26 := by
  exact h.finish.2.2.2.1.trans h.slots.2.2.2.2.2.1

#print axioms Start.keyColumn
#print axioms Start.proofColumn
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize
