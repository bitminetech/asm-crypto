import Proofs.KzgVerifyBlobKzgProofBatch.X86DifferenceNeg

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Negate
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Crypto.Kzg.VerifyImpl.X86_64

def Path (ctx : Context) (s : Cpu) (e : Events) : Prop :=
  Crypto.KzgFrNeg.X86_64.Replay Crypto.KzgFrNeg.x86Instructions (target ctx) ctx.auth s Crypto.KzgFrNeg.X86_64.program e (out s)

variable {ctx : Context} {v : Input} {r : Region} {a : Batch} {i : Nat} {s t : Cpu} {x y : Values}

theorem Site.pair (h : Site ctx r v.blobs.size i s) (j : Site ctx r v.blobs.size i t)
    (ready : Ready r v.capacity v.blobs.size)
    (leftRow : Differences.Current v r (byteView s.mem) a i x)
    (rightRow : Differences.Current v r (byteView t.mem) a i y)
    (sameSP : PointArgs.sp s = PointArgs.sp t) :
    ∃ e, List.length e ≤ 64 ∧ Path ctx s e ∧ Path ctx t e := by
  have src := h.src.trans j.src.symm
  have dst := h.dst.trans j.dst.symm
  have here := h.pc.trans j.pc.symm
  let a₁ := h.child ready leftRow
  let a₂ := j.child ready rightRow
  have pathS := Neg.replay a₁
  have pathT := Neg.replay a₂
  rw [show a₁.cpu = s by rfl,show a₁.authority = ctx.auth by rfl] at pathS
  rw [show a₂.cpu = t by rfl,show a₂.authority = ctx.auth by rfl] at pathT
  obtain ⟨e,left⟩ := pathS
  obtain ⟨f,right⟩ := pathT
  have sameTrace := Crypto.KzgFrNeg.X86_64.public_trace left right ⟨here,src,dst,sameSP⟩
    h.pc
  rw [← sameTrace] at right
  exact ⟨_,by rw [left.event_count];decide +kernel,left,right⟩

#print axioms Site.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Negate
