import Proofs.KzgVerifyBlobKzgProofBatch.ARMRowFlow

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

open Initial (records)
variable {c : Validation.Context} {parent : BorrowScope} {v : Input} {w : Buffers}
    {i : Nat} {a : Batch} {trace : Validation.Trace} {k : Option Check}
    {child : Extension (records c parent)}

theorem validation (accept : Contains child (Decoder (records c parent)))
    (compute : Contains child (Computing (records c parent)))
    (amount : Contains child (Amount (records c parent)))
    (h : Validation.Run c v w i s trace t k) (pre : Rows v w.scratch s.mem i a)
    (g : Rights (records c parent) s) :
    Flow (records c parent) child s trace.observations t := by
  apply validate h pre g
  intro j b z tr out check turn _ rights
  exact row accept compute amount rights turn.body

#print axioms validation
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
