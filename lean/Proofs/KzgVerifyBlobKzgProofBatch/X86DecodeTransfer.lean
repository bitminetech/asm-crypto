import Proofs.KzgVerifyBlobKzgProofBatch.X86DecodeLanding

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

variable {child : Extension ctx}

open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)

theorem prepare {l : Layout} {b : Bool} (g : Rights ctx s)
    (h : Calculate.Start b l ctx.profile ctx.base ctx.adx ctx.auth s) :
    Flow ctx child s (Calculate.prepareLog b ctx.profile ctx.base s)
      (Calculate.launch b ctx.profile ctx.base s) := by
  cases b
  · exact .wrapper g h.challenge.1
  · exact .wrapper g h.evaluate.1

#print axioms prepare
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
