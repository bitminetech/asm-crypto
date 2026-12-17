import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMValidator
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Region Address)
open Crypto.KzgCellIndices.ARM64

variable {s v u : State} {b : Buffers} {q : Request} {fixed : Region → Prop} {base : Address}

theorem Launch.indices (h : Launch s v u .indices base) (a : EntryData s b q fixed)
    (work : Working v b q q.m)
    (input : v.readReg64 .x0 = b.cellIndices.data)
    (count : v.readReg64 .x1 = b.request.base + 16#64)
    (code : fixed ⟨CallSite.indices.target base,44⟩)
    (live : v.status = .Running)
    (rom : (image (CallSite.indices.target base)).CodeLoaded u.mem)
    (rights : AccessRights b (stack s) fixed u) :
    IndexEntry b q (stack s) fixed (CallSite.indices.target base) u := by
  obtain ⟨raw,_,prepared⟩ := (h.stable a work.ready).transport work.ready work.payload
  exact ⟨work.ready,raw,h.pc,code,h.first.trans input,h.frame.align,h.status.trans live,rom,
    h.second.trans count,prepared work.table.complete,rights.read⟩

#print axioms Launch.indices
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
