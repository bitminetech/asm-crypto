import Proofs.KzgVerifyBlobKzgProofBatch.ARMChallengeFlow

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

variable {child : Extension ctx}

open Crypto.Kzg.VerifyBlobKzgProofBatch.Hash (Layout)
open EthLib.Cryptography.Kzg (Blob Bytes48)
open Crypto.Baseline (Region)

theorem row {img : Crypto.Kzg.Challenge.ARM64.Image} {l : Layout}
    {proofs : Region} {k : Address} {b : Blob} {c proof : Bytes48}
    {trace : Calculate.RowTrace} {which : Check}
    (accept : Contains child (Decoder ctx)) (compute : Contains child (Computing ctx))
    (amount : Contains child (Amount ctx)) (g : Rights ctx s)
    (h : Calculate.Body img l proofs ctx.profile ctx.base k b c proof s trace t which) :
    Flow ctx child s trace.observations t := by
  cases h with
  | commitment run _ _ =>
    simpa only [Calculate.RowTrace.observations,List.append_nil] using point accept g run
  | parse start _ run _ _ =>
    simpa only [Calculate.RowTrace.observations,List.append_nil] using throughParser accept g start run
  | proofPoint prep _ evalRun proofRun _ =>
    have front := parsed accept g prep.before
    have setup := prepare (child := child) amount front.next prep.challenge.start
    have digest := hash compute setup.next prep.run
    have args := prepare (child := child) amount digest.next prep.start
    have poly := evaluate compute args.next evalRun
    have last := point accept poly.next proofRun
    simpa only [Calculate.RowTrace.observations,List.append_assoc] using
      ((((front.append setup).append digest).append args).append poly).append last

#print axioms row
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
