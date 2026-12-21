import Proofs.KzgVerifyBlobKzgProofBatch.X86DecodeVisit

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

open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)
open EthLib.Cryptography.Kzg (Blob Bytes48)
variable {l : Layout} {b : Blob} {c : Bytes48} {args pointLog : Events}

theorem parsed (accept : Contains child (Decoder ctx)) (g : Rights ctx s)
    (text : Crypto.Kzg.VerifyImpl.X86_64.Stages.Held
      (Crypto.KzgValidateG1.X86_64.family ctx.adx (Validate.target ctx.base)) ctx.parent)
    (h : Calculate.PrefixRun l ctx.profile ctx.base b c ctx.adx ctx.auth s t u args pointLog ops body) :
    Flow ctx child s (args ++ pointLog ++ Reject.passLog .commitment ctx.base t ++ ops ++ body ++
      Reject.passLog .parse ctx.base u) (Reject.next .parse ctx.base u) := by
  have first := throughParser accept g text h.commitment h.parse
  exact first.append (.wrapper first.next (h.gate.run h.zero).1)

#print axioms parsed
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
