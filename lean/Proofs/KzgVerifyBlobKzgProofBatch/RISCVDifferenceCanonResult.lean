import Proofs.KzgVerifyBlobKzgProofBatch.RISCVDifferenceCanon

set_option autoImplicit false
set_option maxRecDepth 52000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Canonical
open Crypto.Baseline (Address Region Authority BorrowScope)
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.RISCV64 (CPU Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.FrToBytes.RISCV64 (Image)

open Records (Context Events)
open Differences (Current neg scalar tmp multiple dest product Progress)
open Crypto.Kzg.BatchImages.Workspace (Ready)

open Crypto.Kzg.FrCanonical.RISCV64 (inputRegion outputRegion stackRegion)
open Crypto.Kzg.G1Fft.RISCV64.Session.Canonical (Serial)
open Crypto.Kzg.BatchInverse (residue)
open VerifyImpl (field ScalarAt)

variable {ctx : Context} {v : Input} {r : Region} {a : Batch} {i : Nat} {s t : CPU} {row : Values}
    {e : Events}

theorem Site.completed (h : Site ctx r s) (ready : Ready r v.capacity v.blobs.size)
    (before : Differences.Current v r s.mem a i row)
    (input : ScalarAt s.mem (neg r).base (-row.y))
    (run : Serial (h.child ready) e t) :
    t.pc = link ctx ∧ t.reg 2 = s.reg 2 ∧
    Differences.Current v r t.mem a i row ∧
    residue t.mem (scalar r).base = (-row.y).val := by
  have output : field t.mem (outputRegion s).base =
      FrCanonical.referenceBytes (field s.mem (inputRegion s).base) := run.bytes
  have outside : ∀ p, ¬(stackRegion s).Contains p → ¬(outputRegion s).Contains p →
      t.mem.cells p = s.mem.cells p := run.outside
  rw [h.src,h.dst] at output
  rw [h.dst] at outside
  refine ⟨run.kept.pc.trans h.ret,run.kept.stack,before.canonical ready input output ?_⟩
  intro q hit
  apply outside
  intro bad
  apply h.far q
  refine ⟨?_,hit⟩
  exact bad

#print axioms Site.completed
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Canonical
