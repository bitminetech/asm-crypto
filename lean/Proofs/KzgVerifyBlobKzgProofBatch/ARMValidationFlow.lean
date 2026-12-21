import Proofs.KzgVerifyBlobKzgProofBatch.ARMEntryFlow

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
open Loops (testState backState)
variable {c : Validation.Context} {parent : BorrowScope} {v : Input} {w : Buffers}
    {i : Nat} {a : Batch} {trace : Validation.Trace} {k : Option Check}
    {child : Extension (records c parent)}

theorem validate (h : Validation.Run c v w i s trace t k) (pre : Rows v w.scratch s.mem i a)
    (g : Rights (records c parent) s)
    (visit : ∀ {j b z row out check}, Validation.Turn c v w j z row out check →
      Rows v w.scratch z.mem j b →
      Rights (records c parent) (testState z) →
      Flow (records c parent) child (testState z) row.observations out) :
    Flow (records c parent) child s trace.observations t := by
  induction h generalizing a with
  | stop done guard => exact .wrapper g guard.run
  | @fail i s row u check turn bad exit =>
    obtain ⟨failure,raw⟩ := turn.failure pre bad
    have run := Reject.rejected_placed failure exit.profile c.base u exit.pc exit.code exit.live raw exit.stack.1 exit.stack.2
    have front := Flow.wrapper (child := child) g turn.guard.run
    have body := visit turn pre front.next
    exact (front.append body).append (.wrapper body.next run.1)
  | more turn ok gate jump rest ih =>
    obtain ⟨_,after⟩ := turn.advance pre ok gate jump
    have front := Flow.wrapper (child := child) g turn.guard.run
    have body := visit turn pre front.next
    have branch := Flow.wrapper (child := child) body.next (gate.run ok).1
    have back := Flow.wrapper (child := child) branch.next jump.run
    exact (((front.append body).append branch).append back).append (ih after back.next)

#print axioms validate
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
