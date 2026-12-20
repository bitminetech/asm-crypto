import Proofs.KzgVerifyBlobKzgProofBatch.ARMPacketCountRun
import Proofs.KzgVerifyBlobKzgProofBatch.ARMTransferFront

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketCount
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Imported (BorrowEnvironment)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Transport (origin destAddr)
open Differences (pairs Sums Copied)
open Crypto.Kzg.BatchImages.Workspace (slot)

structure Setup (ctx : Context) (r : Region) (s : State) where
  first : Start ctx r s
  mid : State
  actual : mid = cpu s
  copy : Transport.Site ctx .proofs mid

variable {ctx : Context} {v : Input} {r : Region} {s t u : State} {a : Batch}

theorem Setup.state (h : Setup ctx r s) :
    h.mid.sp = s.sp ∧ origin ctx.base h.mid .proofs = (slot r 524352 144).base ∧
    destAddr h.mid .proofs = pairs r + 8#64 ∧
    h.mid.mem = s.mem.write64 (pairs r) 2#64 := by
  obtain ⟨_,sp,base,work,ram⟩ := h.first.state
  rw [h.actual]
  refine ⟨sp,?_,?_,ram⟩
  · rw [origin,work,BitVec.add_assoc]
    rfl
  · rw [destAddr,base]

def Setup.trace (h : Setup ctx r s) := log s ++ h.copy.trace

theorem Setup.result (h : Setup ctx r s) (ready : Ready r v.capacity v.blobs.size)
    (before : Sums v r s.mem a) :
    h.copy.out.pc = ctx.base + 1208#64 ∧ h.copy.out.sp = s.sp ∧
    Copied v r h.copy.out.mem a ∧ h.trace.length ≤ 155 := by
  obtain ⟨sp,src,dst,stored⟩ := h.state
  obtain ⟨pc,stack,ram,cost⟩ := h.copy.result
  rw [src,dst] at ram
  refine ⟨pc,stack.trans sp,(before.store ready stored).copy ready ram,?_⟩
  rw [trace,List.length_append]
  exact Nat.add_le_add (length s) cost

theorem Setup.pair (h : Setup ctx r s) (g : Setup ctx r t)
    (same : s.sp = t.sp) : h.trace = g.trace := by
  obtain ⟨sp,src,dst,_⟩ := h.state
  obtain ⟨sp',src',dst',_⟩ := g.state
  have eq := h.copy.same g.copy (sp.trans (same.trans sp'.symm))
    (src.trans src'.symm) (dst.trans dst'.symm)
  rw [trace,trace,h.first.trace g.first same,eq]

#print axioms Setup.state
#print axioms Setup.result
#print axioms Setup.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.PacketCount
