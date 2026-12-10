import Proofs.BlsG1Neg.RISCV64ActualScope
import Proofs.HMACSHA256.RegionSlice

namespace Crypto.BlsG1Neg.RISCV64Actual
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsG1Neg.ARM64 (coordinate coordinateRegion coordinate_valid coordinate_inside)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

def stageRegion (s : CPU) : Region := ⟨frameBase s, 48⟩
def savedRegion (s : CPU) : Region := ⟨frameBase s + 48#64, 104⟩

theorem Invocation.stageValid {base : Addr} (c : Invocation base) : (stageRegion c.cpu).Valid := by
  have eq : stageRegion c.cpu = regionSlice (frameRegion c.cpu) 0 48 := by simp [stageRegion, regionSlice, frameRegion]
  rw [eq]
  exact regionSlice_valid _ _ _ c.frameExtent (show _ ≤ 160 by decide)

theorem Invocation.savedValid {base : Addr} (c : Invocation base) : (savedRegion c.cpu).Valid := by
  have eq : savedRegion c.cpu = regionSlice (frameRegion c.cpu) 48 104 := rfl
  rw [eq]
  exact regionSlice_valid _ _ _ c.frameExtent (show _ ≤ 160 by decide)

theorem Invocation.stageInside {base : Addr} (c : Invocation base) (p : Addr) (hit : (stageRegion c.cpu).Contains p) :
    (frameRegion c.cpu).Contains p := by
  have eq : stageRegion c.cpu = regionSlice (frameRegion c.cpu) 0 48 := by simp [stageRegion, regionSlice, frameRegion]
  rw [eq] at hit
  exact regionSlice_inside _ _ _ c.frameExtent (show _ ≤ 160 by decide) p hit

theorem Invocation.savedInside {base : Addr} (c : Invocation base) (p : Addr) (hit : (savedRegion c.cpu).Contains p) :
    (frameRegion c.cpu).Contains p := by
  have eq : savedRegion c.cpu = regionSlice (frameRegion c.cpu) 48 104 := rfl
  rw [eq] at hit
  exact regionSlice_inside _ _ _ c.frameExtent (show _ ≤ 160 by decide) p hit

theorem Invocation.coordinate_disjoint {base : Addr} (c : Invocation base) (i j : Fin 3) :
    (coordinateRegion (source c.cpu) i).Disjoint (coordinateRegion (destination c.cpu) j) :=
  fun p h => c.disjoint p ⟨coordinate_inside c.inputExtent i h.1, coordinate_inside c.outputExtent j h.2⟩

set_option maxRecDepth 8192 in
theorem Invocation.memory_prepared {base : Addr} (c : Invocation base) :
    (prepared c.cpu).mem = writeCoordinate
      (writeCoordinate (writeCoordinate (frameMemory c.cpu) (source c.cpu) (destination c.cpu))
        (source c.cpu + 96#64) (destination c.cpu + 96#64)) (source c.cpu + 48#64) (frameBase c.cpu) := by
  have zero (p : Addr) : coordinate p 0 = p := BitVec.add_zero p
  have yStage : (copyRegion (source c.cpu + 48#64) 6).Disjoint (copyRegion (frameBase c.cpu) 6) := by
    intro p both
    apply c.separation p (.inr (.inr (.inr (coordinate_inside c.inputExtent 1 (by simpa [copyRegion, coordinateRegion, coordinate] using both.1)))))
    exact .inr (c.stageInside p (by simpa [copyRegion, stageRegion] using both.2))
  exact prepared_memory c.cpu
    (by simpa only [coordinateRegion, zero] using coordinate_valid c.inputExtent 0)
    (by simpa only [coordinateRegion, zero] using coordinate_valid c.outputExtent 0)
    (coordinate_valid c.inputExtent 2) (coordinate_valid c.outputExtent 2)
    (coordinate_valid c.inputExtent 1) (by simpa [copyRegion, stageRegion] using c.stageValid)
    (by simpa only [coordinateRegion, zero] using c.coordinate_disjoint 0 0)
    (c.coordinate_disjoint 2 2) yStage

#print axioms Invocation.memory_prepared
end Crypto.BlsG1Neg.RISCV64Actual
