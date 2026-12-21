import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDecodeTransfer

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)

open Crypto.BlsClearCofactor.RISCV64 (Ambient Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed Grants)
local notation "StagesRun" => Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled

variable {ctx : Context} {s t u : CPU} {e f : Log} {ops : Events}

variable {child : Extension ctx}

open Crypto.BlsClearCofactor.RISCV64 (Included)
open Crypto.BlsCoreVerify.RISCV64.Stages (keyAfter key_outside)
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64 (PointSite)
open Crypto.KzgValidateG1.RISCV64 (Event scopeAt)
open Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Point (retained row bytes)
open Crypto.BlsG2Decode.RISCV64 (nested)
open PointArgs (launch)
variable {env : Ambient ctx.parent} {tick : Nat} {m n d : Machine} {x y z : CPU}
    {r : PointRow} {es : List Event}

open Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Point (reg)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes)

theorem Landing.source (h : Landing ctx child env tick m s x r n y)
    (start : Validate.Start r ctx.profile ctx.base s) (valid : r.Valid)
    (i : Site ctx (entry ctx r {s with mem := y.mem})) :
    callerBytes (entry ctx r {s with mem := y.mem}) = r.read s.mem :=
  (bytes (h.start.enter.2.1.resources valid i.call) h.moved.agree i.inside).trans start.bytes

theorem Landing.pair {other : Ambient ctx.parent} {a b : Machine} {v w : CPU}
    (h : Landing ctx child env tick m s x r n y)
    (k : Landing ctx child other tick a t v r b w)
    (accept : Contains child (Decoder ctx))
    (one : Validate.Start r ctx.profile ctx.base s)
    (two : Validate.Start r ctx.profile ctx.base t)
    (valid : r.Valid)
    (left : Site ctx (entry ctx r {s with mem := y.mem}))
    (right : Site ctx (entry ctx r {t with mem := w.mem}))
    (stack : s.reg 2 = t.reg 2) (data : r.read s.mem = r.read t.mem) :
    ∃ es d u z f q o, es.length ≤ Crypto.KzgValidateG1.RISCV64.instructionBound ∧
      Exit ctx child env tick m s x r es d u z ∧ Exit ctx child other tick a t v r es f q o := by
  have values := (h.source one valid left).trans (data.trans (k.source two valid right).symm)
  obtain ⟨args,es,d,f,z,o,limit,first,last⟩ :=
    h.start.pair valid k.start stack left.call right.call values
      (nested env left.inside (tick + (launchLog r s).length)).schedule
      (nested other right.inside (tick + (launchLog r t).length)).schedule
      h.moved.board k.moved.board h.moved.state k.moved.state
  obtain ⟨u,run⟩ := h.close accept one valid left first
  obtain ⟨q,finish⟩ := k.close accept two valid right last
  exact ⟨es,d,u,z,f,q,o,limit,run,finish⟩

#print axioms Landing.source
#print axioms Landing.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
