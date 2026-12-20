import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCallerRowStart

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


open Entrance (Entry Matched Same opened)
attribute [local irreducible] cpu Entrance.cpu opened first
variable {ctx : Context} {s t u z : CPU} {v : Input} {e : Events}

open Crypto.BlsMillerLoop (Unchanged)
variable {l : Caller.Layout}
open Loops (Guard testState)
variable {i : Nat}
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64 (PointSite)
open Crypto.BlsClearCofactor.RISCV64 (Ambient Included Live)
open Crypto.RISCV64.SailPort (Machine)
open Crypto.KzgValidateG1.RISCV64 (scopeAt)

def Cursor.key (h : Cursor ctx l v s i t) (setup : Setup ctx l v s)
    (ok : (l.buffers v).Valid v) (lt : i < v.blobs.size)
    (actual : CPU) (start : Validate.Start (((l.buffers v).layout v i).row.point (l.buffers v).commitments false) ctx.profile ctx.base actual)
    (site : PointSite (Validate.target ctx.base) (PointArgs.launch false ctx.profile ctx.base actual))
    (ambient : Ambient ctx.parent) (tick : Nat) (machine : Machine)
    (inside : Included (scopeAt (Validate.target ctx.base) (PointArgs.launch false ctx.profile ctx.base actual)) ctx.parent)
    (live : Live ctx.parent machine (PointArgs.launch false ctx.profile ctx.base (testState t)) (PointArgs.launch false ctx.profile ctx.base actual)) :
    Validate.Decoder (((l.buffers v).layout v i).row.point (l.buffers v).commitments false)
      ctx.profile ctx.base (frame s).body (ok.key lt) (testState t) := by
  have facts := h.fields ok lt
  exact ⟨h.enter setup lt,ok.point lt false,facts.1,facts.2.1,actual,start,site,
    ctx.parent,ambient,tick,machine,inside,live⟩

#print axioms Cursor.key
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Initialize
