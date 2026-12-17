import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMEarly
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMStartTable
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Region)

open Crypto.HMACSHA256.ARM64 (writeWords_canRead)
variable {s u : State} {b : Buffers} {q : Request} {fixed : Region → Prop}

theorem EntryData.screened (a : EntryData s b q fixed)
    (first : s.mem.canRead (b.cellIndices.region.base + 16#64) 8 = true)
    (second : s.mem.canRead (b.cells.region.base + 16#64) 8 = true)
    (third : s.mem.canRead (b.proofs.region.base + 16#64) 8 = true) :
    BeforeWrite s (afterGuard s) ∧ ∃ u, Screen b q s u := by
  obtain ⟨c,k,p,pc⟩ := entry_decision a.arguments a.regions.toValid a.save
  refine ⟨a.opened c k,?_⟩
  apply screen a.regions.toValid p pc
  · rw [k.memory,c.memory]
    exact writeWords_canRead _ _ _ _ _ _ first
  · rw [k.memory,c.memory]
    exact writeWords_canRead _ _ _ _ _ _ second
  · rw [k.memory,c.memory]
    exact writeWords_canRead _ _ _ _ _ _ third

#print axioms EntryData.screened
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
