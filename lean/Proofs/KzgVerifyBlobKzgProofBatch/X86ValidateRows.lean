import Proofs.KzgVerifyBlobKzgProofBatch.X86RowFlow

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

open Initial (records)
variable {c : Validation.Context} {parent : BorrowScope} {v : Input} {w : Buffers}
    {i : Nat} {a : Batch} {trace : Validation.Trace} {k : Option Check}
    {child : Extension (records c parent)}

theorem validation (accept : Contains child (Decoder (records c parent)))
    (compute : Contains child (Computing (records c parent)))
    (grant : ∀ j, j < v.blobs.size → LayoutRights (records c parent) c.image (w.layout v j) c.stack)
    (h : Validation.Run c v w i s trace t k) (pre : Rows v w.scratch (Crypto.X86_64.byteView s.mem) i a)
    (g : Rights (records c parent) s) :
    Flow (records c parent) child s trace.observations t := by
  apply validate h pre g
  intro j b z tr out check turn _ rights
  exact row accept compute (grant j turn.lt) rights turn.body

#print axioms validation
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
