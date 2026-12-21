import Proofs.KzgVerifyBlobKzgProofBatch.ARMExecutions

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

open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
open Initial (records)
open Initialize (frame first)
variable {parent : BorrowScope} {p : Validation.Context} {v : Input} {w : Buffers}
    {cfg out : Address} {rom : Rom} {time : Nat} {l : Caller.Layout}

theorem rejectionLive {i : Nat} {a : Batch} {tr : Validation.Trace} {k : Option Check}
    (h : Validation.Run p v w i s tr t k) (pre : Rows v w.scratch s.mem i a)
    (halt : k ≠ none) : t.status = .Running := by
  induction h generalizing a with
  | stop _ _ => exact absurd rfl halt
  | @fail i s row u check turn bad exit =>
    obtain ⟨failure,raw⟩ := turn.failure pre bad
    exact (Reject.rejected_placed failure exit.profile p.base u exit.pc exit.code exit.live raw exit.stack.1 exit.stack.2).2.2.1
  | more turn ok gate jump _ ih =>
    obtain ⟨_,after⟩ := turn.advance pre ok gate jump
    exact ih after halt

theorem liveEnd {α : Type} {programs : α → Arm64.Program} (path : LinkedExecution programs s ops t) :
    t.status = .Running := by
  induction path with
  | nil _ running => exact running
  | step _ _ _ _ _ ih => exact ih

#print axioms liveEnd

theorem journeyLive {tr : Journey.Trace} (valid : w.Valid v)
    (h : Journey.Run parent p rom v w cfg out time s tr t) : t.status = .Running := by
  cases h with
  | early path => exact liveEnd path.path
  | full _ rest =>
    cases rest with
    | checked _ exit => exact exit.result.live
    | rejected run =>
      cases run with
      | rejected start =>
        cases start with
        | rejected checked _ => exact rejectionLive checked valid.start (by simp)

#print axioms rejectionLive
#print axioms journeyLive
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
