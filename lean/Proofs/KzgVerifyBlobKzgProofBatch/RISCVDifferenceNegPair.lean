import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDifferenceNeg

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Negate
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Crypto.Kzg.VerifyImpl.RISCV64

def Path (ctx : Context) (s : CPU) (e : Events) : Prop :=
  Crypto.Poly1305.RISCV64.Replay Crypto.KzgFrNeg.riscvInstructions (target ctx) s Crypto.KzgFrNeg.RISCV64.program e (out s)

variable {ctx : Context} {v : Input} {r : Region} {a : Batch} {i : Nat} {s t : CPU} {x y : Values}

theorem Site.pair (h : Site ctx r v.blobs.size i s) (j : Site ctx r v.blobs.size i t)
    (ready : Ready r v.capacity v.blobs.size)
    (leftRow : Differences.Current v r s.mem a i x)
    (rightRow : Differences.Current v r t.mem a i y)
    (sameSP : s.reg 2 = t.reg 2) :
    ∃ e, List.length e ≤ 64 ∧ Path ctx s e ∧ Path ctx t e := by
  have src := h.src.trans j.src.symm
  have dst := h.dst.trans j.dst.symm
  have here := h.pc.trans j.pc.symm
  let a₁ := h.child ready leftRow
  let a₂ := j.child ready rightRow
  have pathS := Neg.replay a₁
  have pathT := Neg.replay a₂
  rw [show a₁.cpu = s by rfl] at pathS
  rw [show a₂.cpu = t by rfl] at pathT
  obtain ⟨_,_,_,l⟩ := pathS
  obtain ⟨_,_,_,r⟩ := pathT
  have sameTrace := Crypto.KzgFrNeg.RISCV64.path_public l r
    ⟨here,h.ret.trans j.ret.symm,sameSP,dst,src⟩
  have left := l.full
  have right := r.full
  rw [← sameTrace] at right
  exact ⟨_,by rw [left.event_count];decide +kernel,left,right⟩

#print axioms Site.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Negate
