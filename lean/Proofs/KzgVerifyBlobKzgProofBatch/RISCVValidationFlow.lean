import Proofs.KzgVerifyBlobKzgProofBatch.RISCVEntryFlow

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)

open Crypto.BlsClearCofactor.RISCV64 (Ambient Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed Grants)
local notation "StagesRun" => Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled

variable {ctx : Context} {s t u : CPU} {e f : Log} {ops : Events}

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
    have run := Reject.rejected_placed failure exit.profile c.base u exit.pc exit.code exit.entry raw exit.grants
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
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
