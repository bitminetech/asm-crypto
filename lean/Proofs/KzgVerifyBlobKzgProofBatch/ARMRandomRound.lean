import Proofs.KzgVerifyBlobKzgProofBatch.ARMRandomFlow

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

variable {child : Extension ctx} {v : Input} {w : Buffers} {a : Batch}

theorem randomRound {time : Nat} {tr : RandomStage.Trace}
    (encode : Contains child (Encoding ctx)) (accept : Contains child (Randomizing ctx))
    (g : Rights ctx s) (h : RandomStage.Run ctx w v a time s tr t) :
    Flow ctx child s tr.observations t := by
  cases h with
  | @done head rows i args sha j setup body u site reduce written hashed finished =>
    have start := Flow.wrapper (child := child) g written.header
    have records := transcript encode start.next written.records.run
    have headArgs := Flow.wrapper (child := child) records.next hashed.path
    have digest := randomHash accept headArgs.next hashed.hash
    have tailArgs := Flow.wrapper (child := child) digest.next finished.path
    have field := randomReduce accept tailArgs.next finished.run
    exact ((((start.append records).append headArgs).append digest).append tailArgs).append field

#print axioms randomRound
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
