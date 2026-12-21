import Proofs.KzgVerifyBlobKzgProofBatch.X86ChallengeFlow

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
open EthLib.Cryptography.Kzg (Blob Bytes48)
open Crypto.Baseline (Region)

theorem row {img : Crypto.Kzg.Challenge.X86_64.Image} {l : Layout}
    {proofs : Region} {k : Address} {b : Blob} {c proof : Bytes48}
    {trace : Calculate.RowTrace} {which : Check}
    (accept : Contains child (Decoder ctx)) (compute : Contains child (Computing ctx))
    (grant : LayoutRights ctx img l k) (g : Rights ctx s)
    (h : Calculate.Body img l proofs ctx.profile ctx.base k b c proof ctx.adx ctx.auth s trace t which) :
    Flow ctx child s trace.observations t := by
  cases h with
  | commitment run _ _ =>
    simpa only [Calculate.RowTrace.observations,List.append_nil] using point accept g grant.pointCode run
  | parse start _ run _ _ =>
    simpa only [Calculate.RowTrace.observations,List.append_nil] using throughParser accept g grant.pointCode start run
  | proofPoint prep _ evalRun proofRun _ =>
    have front := parsed accept g grant.pointCode prep.before
    have setup := prepare (child := child) front.next prep.challenge.start
    have digest := challenge compute grant setup.next prep.challenge.invoke prep.run
    have args := prepare (child := child) digest.next prep.start
    have poly := polynomial compute grant args.next prep.eval.invoke (prep.start.evaluate.2.2.1.trans prep.stack) evalRun
    have last := point accept poly.next grant.pointCode proofRun
    simpa only [Calculate.RowTrace.observations,List.append_assoc] using
      ((((front.append setup).append digest).append args).append poly).append last

#print axioms row
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
