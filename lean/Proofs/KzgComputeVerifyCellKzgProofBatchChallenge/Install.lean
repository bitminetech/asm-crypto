import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Table

set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.Buffers
open Crypto.Baseline (Address Region)
open Arm64 (Memory)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords)

def putRequest (mem : Memory) (base m table n indices cells body proofs : Address) :=
  let a := (mem.write64 base m).write64 (base+8#64) table
  let b := (a.write64 (base+16#64) n).write64 (base+24#64) indices
  let c := (b.write64 (base+32#64) cells).write64 (base+40#64) body
  c.write64 (base+48#64) proofs

theorem install_eq (b : Buffers) (q : Request) (mem : Memory) :
    b.install q mem = putRequest mem b.request.base (BitVec.ofNat 64 q.m) (b.table q.m).base
      (BitVec.ofNat 64 q.n) b.commitmentIndices.data b.cellIndices.data b.cells.data b.proofs.data := by
  simp (config := {decide := true}) [install,writeWords,headerWord,putRequest,layout,
    CellChallenge.RequestLayout.header]

structure Lists (b : Buffers) (m : Memory) : Prop where
  commitments : b.commitments.region.base + m.read64 (b.commitments.region.base + 8#64) = b.commitments.data
  commitmentIndices : b.commitmentIndices.region.base + m.read64 (b.commitmentIndices.region.base + 8#64) =
    b.commitmentIndices.data
  cellIndices : b.cellIndices.region.base + m.read64 (b.cellIndices.region.base + 8#64) = b.cellIndices.data
  cells : b.cells.region.base + m.read64 (b.cells.region.base + 8#64) = b.cells.data
  proofs : b.proofs.region.base + m.read64 (b.proofs.region.base + 8#64) = b.proofs.data

theorem Headers.lists {b : Buffers} {q : Request} {m : Memory} (a : b.Headers q m) : b.Lists m :=
  ⟨congrArg _ a.commitments.2.1,congrArg _ a.commitmentIndices.2.1,congrArg _ a.cellIndices.2.1,
    congrArg _ a.cells.2.1,congrArg _ a.proofs.2.1⟩

theorem Ready.installed {b : Buffers} {q : Request} {m : Memory}
    (v : b.Ready q) (raw : b.Payload q m) :
    b.Payload q (b.install q m) ∧ b.Built q (b.install q m) 0 := by
  have inside := (v.inside b.request (by simp)).2
  refine ⟨raw.transport v.toValid ?_,Buffers.installed b q m⟩
  intro r member
  exact v.install_kept m fun p hp => (v.independent r member).1 p ⟨inside p hp.1,hp.2⟩

theorem Ready.inserted {b : Buffers} {q : Request} {m : Memory} (v : b.Ready q)
    (raw : b.Payload q m) {k : Nat} (a : b.Built q m k) (lt : k < q.m) :
    b.Payload q (b.insert q.m k m) ∧ b.Built q (b.insert q.m k m) (k+1) := by
  obtain ⟨valid,inside⟩ := v.slot ⟨k,lt⟩
  have table := (v.inside (b.table q.m) (by simp)).2
  refine ⟨raw.transport v.toValid ?_,a.extend v lt⟩
  intro r member
  exact write_away m _ _ valid fun p hp => (v.independent r member).1 p ⟨table p (inside p hp.1),hp.2⟩

#print axioms Ready.installed
#print axioms Ready.inserted
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.Buffers
