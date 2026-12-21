import Proofs.KzgVerifyBlobKzgProofBatch.ARMBuildPlan
import Proofs.KzgVerifyBlobKzgProofBatch.CallerPublished

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 18000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Pairing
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


theorem Setup.stackAtCall (h : Setup ctx (l.scratch v) l.settings l.valid s) (d : Tail.Packet l v caller s) :
    h.cpu.sp = (frame caller).child := by
  have eq : h.cpu.sp = s.sp := h.stack
  rw [eq,d.stack]
  simp [Crypto.BlsMillerLoop.Stack.child,frame]

theorem Run.published {tr : Trace} (run : Run ctx (l.scratch v) l.settings l.valid s tr t)
    (d : Tail.Packet l v caller s) (valid : (l.buffers v).Valid v) (space : Caller.Space l v (frame caller))
    (before : Differences.NativePacket (pairs (l.scratch v)) s.mem v.setup a) :
    Caller.Published ctx.parent l v (frame caller) 96 s.mem t.mem ∧ t.status = .Running := by
  cases run with
  | mk h path effect bound =>
    refine ⟨?_,effect.live⟩
    have prior := (h.effect).unpublished space (Initialize.split space.room)
    obtain ⟨_,inside,away⟩ := Initialize.pairStack space.room (h.stackAtCall d)
    apply prior.publish
    apply space.publish (Initialize.split space.room) valid.ready inside away
    have writes := effect.frame
    rw [h.buffers_eq valid.ready before] at writes
    exact writes

#print axioms Setup.stackAtCall
#print axioms Run.published
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Pairing
