import Proofs.KzgVerifyBlobKzgProofBatch.ARMDecodeTransfer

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

theorem arrange {b : Bool} {a c : Events} {op : InstructionObservation}
    (accept : Contains child (Amount ctx)) (g : Rights ctx s)
    (h : Calculate.Path b ctx.profile ctx.base s a op c t) :
    Flow ctx child s (a ++ op :: c) t := by
  have first := Flow.wrapper (child := child) g h.args
  have cost := amountFlow accept first.next h.size
  exact first.append (cost.append (.wrapper cost.next h.edge))

theorem prepare {l : Layout} {b : Bool} (accept : Contains child (Amount ctx)) (g : Rights ctx s)
    (h : Calculate.Start b l ctx.profile ctx.base s) :
    Flow ctx child s (Calculate.prepareLog b ctx.profile ctx.base s)
      (Calculate.launch b ctx.profile ctx.base s) := by
  cases b
  · exact arrange accept g h.challenge.1
  · exact arrange accept g h.evaluate.1

#print axioms arrange
#print axioms prepare
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
