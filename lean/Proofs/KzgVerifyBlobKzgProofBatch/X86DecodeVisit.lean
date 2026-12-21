import Proofs.KzgVerifyBlobKzgProofBatch.X86DecodeFlow

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open X86
open Crypto.Baseline (KeepsBorrowed)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsClearCofactor.X86_64 (Permits)



variable {ctx : Context} {s t u : Cpu} {e f : Log} {ops : Events}

variable {child : Extension ctx} {body : Events}

open Crypto.Baseline (Region)
variable {r : BlobRow} {keys : Region} {args pointLog : Events}

theorem throughParser (accept : Contains child (Decoder ctx)) (g : Rights ctx s)
    (text : Crypto.Kzg.VerifyImpl.X86_64.Stages.Held (Crypto.KzgValidateG1.X86_64.family ctx.adx (Validate.target ctx.base)) ctx.parent)
    (h : Parse.AfterPoint r ctx.profile ctx.base ctx.adx ctx.auth keys s args pointLog t)
    (p : Parse.Stage r ctx.profile ctx.base ctx.adx ctx.auth (Reject.next .commitment ctx.base t) ops body u) :
    Flow ctx child s (args ++ pointLog ++ Reject.passLog .commitment ctx.base t ++ ops ++ body) u := by
  have first := point accept g text h.point
  have gate := Flow.wrapper (child := child) first.next (h.gate.run h.zero).1
  rw [List.append_assoc _ ops body]
  exact (first.append gate).append (parse accept gate.next p)

#print axioms throughParser
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
