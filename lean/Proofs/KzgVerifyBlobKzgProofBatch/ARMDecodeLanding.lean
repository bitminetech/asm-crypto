import Proofs.KzgVerifyBlobKzgProofBatch.ARMDecodeVisit

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.BlsG1Mul.ARM64.Standard (scheduled_owned)

local notation "Machine" => Crypto.ARM64.CallFrame.State


variable {ctx : Context} {s t u : State} {e f : Log} {ops : Events}

variable {child : Extension ctx} {body : Events}

open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)
open EthLib.Cryptography.Kzg (Blob Bytes48)
variable {l : Layout} {b : Blob} {c : Bytes48} {args pointLog : Events}

theorem parsed (accept : Contains child (Decoder ctx)) (g : Rights ctx s)
    (h : Calculate.PrefixRun l ctx.profile ctx.base b c s t u args pointLog ops body) :
    Flow ctx child s (args ++ pointLog ++ Reject.passLog .commitment ctx.base t ++ ops ++ body ++
      Reject.passLog .parse ctx.base u) (Reject.next .parse ctx.base u) := by
  have first := throughParser accept g h.commitment h.parse
  exact first.append (.wrapper first.next (h.gate.run h.zero).1)

#print axioms parsed
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
