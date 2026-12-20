import Proofs.KzgVerifyBlobKzgProofBatch.X86TranscriptLeg

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Records
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Copy.Setup (Entry out prepared)
open Crypto.Kzg.CellChallenge.X86_64 (eventsFor)
def copyLog (ctx : Context) (r : PointRow) (s : Cpu) : Events :=
  eventsFor (Copy.Setup.ops r.proof) s ++ Copy.trace r ctx.base

structure Transfer (ctx : Context) (r : PointRow) (s : Cpu) (xs : Events) (u : Cpu) : Prop where
  valid : r.Valid
  entry : Entry r ctx.adx ctx.profile ctx.base ctx.auth s
  log : xs = copyLog ctx r s
  done : u = out r s

variable {ctx : Context} {r : PointRow} {s t u : Cpu} {xs : Events}

theorem transfer_pair (v : r.Valid) (h : Entry r ctx.adx ctx.profile ctx.base ctx.auth s) (g : Entry r ctx.adx ctx.profile ctx.base ctx.auth t)
    (stack : PointArgs.sp s = PointArgs.sp t) :
    ∃ es, Transfer ctx r s es (out r s) ∧ Transfer ctx r t es (out r t) := by
  refine ⟨_,⟨v,h,rfl,rfl⟩,v,g,?_,rfl⟩
  rw [copyLog,copyLog,h.trace g stack]

theorem Transfer.result (h : Transfer ctx r s xs u) :
    Transcript.Copied r (byteView s.mem) (byteView u.mem) ∧ PointArgs.sp u = PointArgs.sp s ∧
    u.rip = ctx.base + (if r.proof then 652#64 else 566#64) := by
  rw [h.done]
  obtain ⟨_,_,data,pc,stack,_⟩ := h.entry.run h.valid
  exact ⟨data,stack,pc⟩


theorem Transfer.replay (h : Transfer ctx r s xs u) :
    ∃ m front back, xs = front ++ back ∧
      Crypto.X86_64.Linked.LinkedReplay (Block.family (Calls.bytes ctx.adx ctx.profile) ctx.base)
        ctx.auth s front m ∧
      Crypto.X86_64.Linked.LinkedReplay (PointArgs.family (Calls.bytes ctx.adx ctx.profile) ctx.base)
        ctx.auth m back u := by
  rw [h.done,h.log]
  obtain ⟨first,last,_⟩ := h.entry.run h.valid
  exact ⟨_,_,_,rfl,first,last⟩

theorem Transfer.length (h : Transfer ctx r s xs u) :
    xs.length = (if r.proof then 55 else 53) := by
  rw [h.log]
  cases r with
  | mk proof input scratch capacity count index => cases proof <;> rfl

#print axioms Transfer.replay
#print axioms Transfer.length
#print axioms transfer_pair
#print axioms Transfer.result
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Records
