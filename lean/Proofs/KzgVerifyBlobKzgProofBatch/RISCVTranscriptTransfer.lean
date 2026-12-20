import Proofs.KzgVerifyBlobKzgProofBatch.RISCVTranscriptLeg

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Copy.Setup (Entry out prepared)

def copyLog (_ctx : Context) (r : PointRow) (s : CPU) : Events :=
  Copy.Setup.events r s

structure Transfer (ctx : Context) (r : PointRow) (s : CPU) (xs : Events) (u : CPU) : Prop where
  valid : r.Valid
  entry : Entry r ctx.profile ctx.base s
  log : xs = copyLog ctx r s
  done : u = out r s

variable {ctx : Context} {r : PointRow} {s t u : CPU} {xs : Events}

theorem transfer_pair (v : r.Valid) (h : Entry r ctx.profile ctx.base s) (g : Entry r ctx.profile ctx.base t)
    (stack : s.reg 2 = t.reg 2) :
    ∃ es, Transfer ctx r s es (out r s) ∧ Transfer ctx r t es (out r t) := by
  refine ⟨_,⟨v,h,rfl,rfl⟩,v,g,?_,rfl⟩
  rw [copyLog,copyLog,h.trace g v stack]

theorem Transfer.result (h : Transfer ctx r s xs u) :
    Transcript.Copied r s.mem u.mem ∧ u.reg 2 = s.reg 2 ∧
    u.pc = ctx.base + (if r.proof then 572#64 else 506#64) := by
  rw [h.done]
  obtain ⟨_,data,pc,_⟩ := h.entry.run h.valid
  have pre : (prepared r s).reg 2 = s.reg 2 := (Copy.Setup.effect r.proof s).2.2.2.2.1
  have prefixOk := h.entry.enter.2.1.prefix_copy h.valid (n := 6) le_rfl
  have reg := prefixOk.preserved 2 (by decide) (by decide) (by decide) (by decide)
  exact ⟨data,reg.trans pre,pc⟩


theorem Transfer.replay (h : Transfer ctx r s xs u) :
    PointArgs.Path ctx.profile ctx.base s xs u := by
  rw [h.done,h.log]
  exact (h.entry.run h.valid).1

theorem Transfer.length (h : Transfer ctx r s xs u) :
    xs.length = (if r.proof then 42 else 40) := by
  rw [h.log]
  cases r with
  | mk proof input scratch capacity count index => cases proof <;> rfl

#print axioms Transfer.replay
#print axioms Transfer.length
#print axioms transfer_pair
#print axioms Transfer.result
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Records
