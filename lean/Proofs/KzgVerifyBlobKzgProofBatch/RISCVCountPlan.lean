import Proofs.KzgVerifyBlobKzgProofBatch.RISCVCountFrame

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketCount
open Records (Context Events Movement)
open Crypto.Baseline (Address Region Authority BorrowScope)
open Initialize (frame)
open Validation (Tables)
open Crypto.RISCV64 (CPU)

variable {ctx : Context} {l : Caller.Layout} {v : Input} {caller s t u f z : CPU}
    {i time : Nat} {y : Bool} {xs es : Events} {b : BlobRow} {r : PointRow}

open Weights (cell array Literal usable)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
variable {a : Batch} {e : Events} {log : Initial.Trace}
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch
open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
open LinearArgs (ops offset call written)
variable {p : Bool} {j : Linear} {rom : Rom}
open Initialize (Columns)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch

open Differences (pairs addr)
open Crypto.Kzg.BatchImages.Workspace (slot)

structure Access (ctx : Context) (s : CPU) : Prop extends Records.Installed ctx s where
  data : Crypto.AES128CTR.RISCV64.DataGrants (ops.map Crypto.AES128CTR.RISCV64.Op.core) s
  copy : Transport.Access ctx .proofs (cpu s)

def Access.setup (g : Access ctx s)
    (d : Tail.Base l v caller s) (pos : s.pc = LinearStage.link ctx .differences) :
    Setup ctx (l.scratch v) s := by
  have h : Start ctx (l.scratch v) s :=
    ⟨pos,d.scratch,g.profile,g.code,g.entry,g.data⟩
  exact ⟨h,_,rfl,g.copy.site h.state.1⟩

#print axioms Access.setup
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.PacketCount
