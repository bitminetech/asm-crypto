import Proofs.KzgVerifyBlobKzgProofBatch.ARMDecodeFlow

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

open Crypto.Baseline (Region)
variable {r : BlobRow} {keys : Region} {args pointLog : Events}

theorem throughParser (accept : Contains child (Decoder ctx)) (g : Rights ctx s)
    (h : Parse.AfterPoint r ctx.profile ctx.base keys s args pointLog t)
    (p : Parse.Stage r ctx.profile ctx.base (Reject.next .commitment ctx.base t) ops body u) :
    Flow ctx child s (args ++ pointLog ++ Reject.passLog .commitment ctx.base t ++ ops ++ body) u := by
  have first := point accept g h.point
  have gate := Flow.wrapper (child := child) first.next (h.gate.run h.zero).1
  rw [List.append_assoc _ ops body]
  exact (first.append gate).append (parse accept gate.next p)

#print axioms throughParser
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
