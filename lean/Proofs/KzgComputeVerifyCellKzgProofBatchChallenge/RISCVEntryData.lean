import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Ownership
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVFrame
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice stackRegion stackRegion_slice regionSlice_inside regionSlice_valid
  regionSlices_disjoint)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches)
open Crypto.HMACSHA256.RISCV64 (enteredFrame_reg)

def stack (s : CPU) := stackRegion (s.reg 2#5) 2992

structure EntryData (s : CPU) (b : Buffers) (q : Request) (fixed : Region → Prop) : Prop where
  regions : Allocation b q (stack s) fixed
  enough : 2992 ≤ (s.reg 2#5).toNat
  aligned : (s.reg 2#5).toNat % 16 = 0
  headers : b.Headers q s.mem
  payload : b.Payload q s.mem
  commitments : s.reg 10#5 = b.commitments.region.base
  commitmentIndices : s.reg 11#5 = b.commitmentIndices.region.base
  cellIndices : s.reg 12#5 = b.cellIndices.region.base
  cells : s.reg 13#5 = b.cells.region.base
  proofs : s.reg 14#5 = b.proofs.region.base
  dest : s.reg 15#5 = b.scratch.base
  result : s.reg 16#5 = b.challenge
  link : (s.reg 1#5).toNat % 2 = 0

variable {s u : CPU} {b : Buffers} {q : Request} {fixed : Region → Prop}

theorem spill_eq (s : CPU) : spill s = regionSlice (stack s) 2880 112 := by
  rw [stack,stackRegion_slice _ _ _ _ (by decide)]
  rfl

namespace EntryData

variable (a : EntryData s b q fixed)
include a

theorem spill_valid : (spill s).Valid := by
  rw [spill_eq]
  exact regionSlice_valid _ _ _ a.regions.stackValid (by change _ ≤ 2992; decide)

theorem spill_inside : ∀ p, (spill s).Contains p → (stack s).Contains p := by
  rw [spill_eq]
  exact regionSlice_inside _ _ _ a.regions.stackValid (by change _ ≤ 2992; decide)

theorem spill_apart {r : Region} (away : (stack s).Disjoint r) : (spill s).Disjoint r :=
  fun p hit => away p ⟨a.spill_inside p hit.1,hit.2⟩

theorem arguments : Arguments (saved s) b q := by
  obtain ⟨h,p⟩ := saved_inputs a.regions.toValid a.spill_valid
    (fun r hr => a.spill_apart (a.regions.stackInput r hr))
    (a.spill_apart a.regions.stackStorage) a.headers a.payload
  refine ⟨h,p,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp (config := {decide := true}) [saved,framed,CPU.reg,CPU.put]
  · exact a.commitments
  · exact a.commitmentIndices
  · exact a.cellIndices
  · exact a.cells
  · exact a.proofs
  · exact a.dest
  · exact a.result

#print axioms arguments
end EntryData
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
