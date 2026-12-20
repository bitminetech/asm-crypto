import Proofs.KzgVerifyBlobKzgProofBatch.ARMDifferenceNeg

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Negate
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Crypto.Kzg.VerifyImpl.ARM64

def Path (ctx : Context) (s : State) (e : Events) : Prop :=
  Crypto.Poly1305.ARM64.Replay (Crypto.KzgFrNeg.ARM64.image (target ctx)) s Crypto.KzgFrNeg.ARM64.program e (out s)

variable {ctx : Context} {v : Input} {r : Region} {a : Batch} {i : Nat} {s t : State} {x y : Values}

theorem Site.pair (h : Site ctx r v.blobs.size i s) (j : Site ctx r v.blobs.size i t)
    (ready : Ready r v.capacity v.blobs.size)
    (leftRow : Differences.Current v r s.mem a i x)
    (rightRow : Differences.Current v r t.mem a i y)
    (sameSP : s.sp = t.sp) :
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
  obtain ⟨e,left⟩ := pathS
  obtain ⟨f,right⟩ := pathT
  have sameTrace := Crypto.KzgFrNeg.ARM64.public_trace left right
    ⟨here,sameSP,by
      intro r hr
      change r ∈ ([0,1,30] : List (BitVec 5)) at hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl|rfl|rfl
      · exact src
      · exact dst
      · exact h.ret.trans j.ret.symm⟩
  rw [← sameTrace] at right
  exact ⟨_,by rw [left.event_count];decide +kernel,left,right⟩

#print axioms Site.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Negate
