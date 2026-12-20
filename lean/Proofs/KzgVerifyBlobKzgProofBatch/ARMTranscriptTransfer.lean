import Proofs.KzgVerifyBlobKzgProofBatch.ARMTranscriptLeg

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Copy.Setup (Entry out prepared)

def copyLog (_ctx : Context) (r : PointRow) (s : State) : Events :=
  Copy.Setup.events r s

structure Transfer (ctx : Context) (r : PointRow) (s : State) (xs : Events) (u : State) : Prop where
  valid : r.Valid
  entry : Entry r ctx.profile ctx.base s
  log : xs = copyLog ctx r s
  done : u = out r s

variable {ctx : Context} {r : PointRow} {s t u : State} {xs : Events}

theorem transfer_pair (v : r.Valid) (h : Entry r ctx.profile ctx.base s) (g : Entry r ctx.profile ctx.base t)
    (stack : s.sp = t.sp) :
    ∃ es, Transfer ctx r s es (out r s) ∧ Transfer ctx r t es (out r t) := by
  refine ⟨_,⟨v,h,rfl,rfl⟩,v,g,?_,rfl⟩
  rw [copyLog,copyLog,h.trace g v stack]

theorem Transfer.result (h : Transfer ctx r s xs u) :
    Transcript.Copied r s.mem u.mem ∧ u.sp = s.sp ∧
    u.pc = ctx.base + (if r.proof then 548#64 else 484#64) := by
  rw [h.done]
  obtain ⟨_,data,pc,stack,_⟩ := h.entry.run h.valid
  exact ⟨data,stack,pc⟩


theorem Transfer.replay (h : Transfer ctx r s xs u) :
    Crypto.ARM64.Linked.LinkedExecution (fun _ : Unit => Calls.program ctx.profile ctx.base) s xs u := by
  rw [h.done,h.log]
  exact (h.entry.run h.valid).1

theorem Transfer.length (h : Transfer ctx r s xs u) :
    xs.length = 8 := by
  rw [h.log]
  cases r with
  | mk proof input scratch capacity count index => cases proof <;> rfl

#print axioms Transfer.replay
#print axioms Transfer.length
#print axioms transfer_pair
#print axioms Transfer.result
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Records
