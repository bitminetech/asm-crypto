import Proofs.KzgVerifyBlobKzgProofBatch.X86Executions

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

open Crypto.Kzg.G1Lincomb.X86_64 (Rom)
open Initial (records)
open Initialize (frame first)
variable [Crypto.BlsG2Double.X86_64.FeatureProfile]
variable {parent : BorrowScope} {p : Validation.Context} {v : Input} {w : Buffers}
    {cfg out : Address} {rom : Rom} {time : Nat} {l : Caller.Layout}

omit [Crypto.BlsG2Double.X86_64.FeatureProfile] in
theorem rejectionLive {i : Nat} {a : Batch} {tr : Validation.Trace} {k : Option Check}
    (h : Validation.Run p v w i s tr t k) (pre : Rows v w.scratch (Crypto.X86_64.byteView s.mem) i a)
    (halt : k ≠ none) : t.ms = none := by
  induction h generalizing a with
  | stop _ _ => exact absurd rfl halt
  | @fail i s row u check turn bad exit =>
    obtain ⟨failure,raw⟩ := turn.failure pre bad
    exact (Reject.rejected_placed failure p.adx exit.profile p.base p.auth u exit.pc exit.image exit.entry exit.live raw exit.grants exit.target exit.ret).2.2.1
  | more turn ok gate jump valid free _ ih =>
    obtain ⟨_,after⟩ := turn.advance pre ok gate jump valid free
    exact ih after halt


theorem journeyLive {tr : Journey.Trace} (valid : w.Valid v)
    (h : Journey.Run parent p rom v w cfg out time s tr t) : t.ms = none := by
  cases h with
  | early path => cases path.result with | rejected _ restored => exact restored.live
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
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
