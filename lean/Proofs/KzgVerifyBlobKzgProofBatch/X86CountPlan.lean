import Proofs.KzgVerifyBlobKzgProofBatch.X86CountFrame

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PacketCount
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : Cpu}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.X86_64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Differences (pairs addr)
open Crypto.Kzg.BatchImages.Workspace (slot)

structure Access (ctx : Context) (s : Cpu) : Prop extends Records.Installed ctx s where
  ready : Crypto.Kzg.CellChallenge.X86_64.Ready ctx.auth s ops
  copy : Transport.Access ctx .proofs (cpu s)

def Access.setup (g : Access ctx s)
    (d : Tail.Base l v caller s) (pos : s.rip = LinearStage.link ctx .differences) (live : s.ms = none) :
    Setup ctx (l.scratch v) s := by
  have h : Start ctx (l.scratch v) s :=
    ⟨pos,d.scratch,g.profile,g.code,g.entry,live,g.ready⟩
  refine ⟨h,_,rfl,g.copy.site h.state.1 ?_⟩
  exact (saved s live).2.2

#print axioms Access.setup
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.PacketCount
