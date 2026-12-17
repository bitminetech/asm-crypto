import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Ownership
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMFrame
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice stackRegion stackRegion_slice regionSlice_inside regionSlice_valid
  regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (enteredState writeWords_canRead)
open Crypto.Kzg.FrPow.ARM64 (SaveGrants)

def stack (s : State) := stackRegion (s.sp) 2832

structure EntryData (s : State) (b : Buffers) (q : Request) (fixed : Region → Prop) : Prop where
  regions : Allocation b q (stack s) fixed
  enough : 2832 ≤ (s.sp).toNat
  aligned : (s.sp).toNat % 16 = 0
  headers : b.Headers q s.mem
  payload : b.Payload q s.mem
  commitments : s.readReg64 .x0 = b.commitments.region.base
  commitmentIndices : s.readReg64 .x1 = b.commitmentIndices.region.base
  cellIndices : s.readReg64 .x2 = b.cellIndices.region.base
  cells : s.readReg64 .x3 = b.cells.region.base
  proofs : s.readReg64 .x4 = b.proofs.region.base
  dest : s.readReg64 .x5 = b.scratch.base
  result : s.readReg64 .x6 = b.challenge
  save : SaveGrants s
  read : ∀ i : Fin 12, s.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true
  readM : s.mem.canRead (b.commitments.region.base + 16#64) 8 = true
  readN : s.mem.canRead (b.commitmentIndices.region.base + 16#64) 8 = true
  readSpace : s.mem.canRead b.scratch.base 8 = true

variable {s u : State} {b : Buffers} {q : Request} {fixed : Region → Prop}

theorem spill_eq (s : State) : spill s = regionSlice (stack s) 2736 96 := by
  rw [stack,stackRegion_slice _ _ _ _ (by decide)]
  rfl

namespace EntryData

variable (a : EntryData s b q fixed)
include a

theorem spill_valid : (spill s).Valid := by
  rw [spill_eq]
  exact regionSlice_valid _ _ _ a.regions.stackValid (by change _ ≤ 2832; decide)

theorem spill_inside : ∀ p, (spill s).Contains p → (stack s).Contains p := by
  rw [spill_eq]
  exact regionSlice_inside _ _ _ a.regions.stackValid (by change _ ≤ 2832; decide)

theorem spill_apart {r : Region} (away : (stack s).Disjoint r) : (spill s).Disjoint r :=
  fun p hit => away p ⟨a.spill_inside p hit.1,hit.2⟩

theorem arguments : Arguments (saved s) b q := by
  obtain ⟨h,p⟩ := saved_inputs a.regions.toValid a.spill_valid
    (fun r hr => a.spill_apart (a.regions.stackInput r hr))
    (a.spill_apart a.regions.stackStorage) a.headers a.payload
  exact ⟨h,p,a.commitments,a.commitmentIndices,a.cellIndices,a.cells,a.proofs,a.dest,a.result,
    writeWords_canRead _ _ _ _ _ _ a.readM,writeWords_canRead _ _ _ _ _ _ a.readN,
    writeWords_canRead _ _ _ _ _ _ a.readSpace⟩

#print axioms arguments
end EntryData
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
