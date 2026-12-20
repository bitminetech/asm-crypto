import Proofs.KzgVerifyBlobKzgProofBatch.ARMCountFrame

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketCount
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Arm64 (State)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : State}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Differences (pairs addr)
open Crypto.Kzg.BatchImages.Workspace (slot)

structure Access (ctx : Context) (s : State) : Prop extends Records.Installed ctx s where
  write : s.mem.canWrite (s.readReg64 .x23 + 524928#64) 8 = true
  copy : Transport.Access ctx .proofs (cpu s)

def Access.setup (g : Access ctx s)
    (d : Tail.Base l v caller s) (pos : s.pc = LinearStage.link ctx .differences) (live : s.status = .Running) :
    Setup ctx (l.scratch v) s := by
  have h : Start ctx (l.scratch v) s :=
    ⟨pos,d.scratch,g.profile,g.code,live,g.write⟩
  refine ⟨h,_,rfl,g.copy.site h.state.1 ?_⟩
  exact (effect s h.write).2.2.1.trans live

#print axioms Access.setup
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketCount
