import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDecodeLanding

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

def launchLog (r : PointRow) (s : CPU) := nativeEvents (PointArgs.log r.proof s)

structure Site (ctx : Context) (x : CPU) : Prop where
  call : PointSite (Validate.target ctx.base) x
  inside : Included (scopeAt (Validate.target ctx.base) x) ctx.parent

structure Exit (ctx : Context) (child : Extension ctx) (env : Ambient ctx.parent)
    (tick : Nat) (m : Machine) (s x : CPU) (r : PointRow) (es : List Event)
    (n : Machine) (t y : CPU) : Prop where
  run : Validate.Stage r ctx.profile ctx.base s (PointArgs.log r.proof s) es t
  visit : Visit ctx child env tick m s x (launchLog r s ++ es.map Crypto.Kzg.VerifyBlobKzgProof.RISCV64.Point.row) n t y

theorem Landing.moved (h : Landing ctx child env tick m s x r n y) :
    Live ctx.parent n (entry ctx r s) (entry ctx r {s with mem := y.mem}) := by
  rw [h.actual]
  exact h.front.live

theorem Landing.close (h : Landing ctx child env tick m s x r n y)
    (accept : Contains child (Decoder ctx))
    (start : Validate.Start r ctx.profile ctx.base s) (valid : r.Valid)
    (i : Site ctx (entry ctx r {s with mem := y.mem}))
    {args : Events} (walk : Validate.Segment r ctx.profile ctx.base {s with mem := y.mem}
      (nested env i.inside (tick + (launchLog r s).length)).schedule n
      args es d z) :
    ∃ u, Exit ctx child env tick m s x r es d u z := by
  have eq := walk.events.trans (h.start.trace start)
  subst args
  let u := keyAfter (scopeAt (Validate.target ctx.base) (entry ctx r {s with mem := y.mem}))
    (entry ctx r s) z
  have stage : Validate.Stage r ctx.profile ctx.base s (PointArgs.log r.proof s) es u :=
    .call (ctx := env) (tick := tick + (launchLog r s).length)
      start valid h.start i.call i.inside h.moved walk
  obtain ⟨path,live,access,result,_⟩ := walk.resume h.start valid i.call i.inside h.moved
  have rights := patched i.call i.inside h.moved walk.callRun h.front.rights
  refine ⟨u,stage,h.front.append ?_⟩
  refine ⟨?_,live,walk.callRun.system,access,rights,⟨result.gp,result.tp⟩⟩
  rw [← h.actual]
  exact .call (accept env (.point h.start.enter.2.1.pc path))

#print axioms Landing.moved
#print axioms Landing.close
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
