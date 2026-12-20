import Proofs.KzgVerifyBlobKzgProofBatch.X86DifferenceCanon

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Canonical
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open X86 (Cpu Mem)
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.Kzg.FrCanonical.X86_64 (stack)


open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Crypto.Kzg.FrCanonical.X86_64 (inputRegion outputRegion wideStack ownedStack)
open Crypto.Kzg.G1Fft.X86_64.Session.Canonical (Serial)
open Crypto.Kzg.BatchInverse (residue)
open VerifyImpl (field ScalarAt)

variable {ctx : Context} {v : Input} {r : Region} {a : Batch} {i : Nat} {s t : Cpu} {row : Values}
    {e : Events}

theorem Site.completed (h : Site ctx r s) (ready : Ready r v.capacity v.blobs.size)
    (before : Differences.Current v r (byteView s.mem) a i row)
    (input : ScalarAt (byteView s.mem) (neg r).base (-row.y))
    (run : Serial (h.child ready) e t) :
    t.rip = link ctx ∧ PointArgs.sp t = PointArgs.sp s + 8#64 ∧
    Differences.Current v r (byteView t.mem) a i row ∧
    residue (byteView t.mem) (scalar r).base = (-row.y).val := by
  have output : field (byteView t.mem) (outputRegion s).base =
      FrCanonical.referenceBytes (field (byteView s.mem) (inputRegion s).base) := run.bytes
  have outside : ∀ p, ¬(ownedStack s).Contains p → ¬(outputRegion s).Contains p →
      (byteView t.mem).cells p = (byteView s.mem).cells p := run.outside
  rw [h.src,h.dst] at output
  rw [h.dst] at outside
  refine ⟨run.kept.pc.trans h.ret,run.kept.stack,before.canonical ready input output ?_⟩
  intro q hit
  apply outside
  intro bad
  apply h.far q
  refine ⟨?_,hit⟩
  unfold Region.Contains ownedStack wideStack at *
  simp only at bad ⊢
  omega

#print axioms Site.completed
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Canonical
