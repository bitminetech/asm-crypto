import Proofs.BlsG1Neg.ARM64ActualScope

namespace Crypto.BlsG1Neg.ARM64Actual
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsG1Neg (copyRegion)
open Crypto.BlsG1Neg.ARM64 (Word wholePoint coordinate coordinateRegion coordinate_valid coordinate_inside)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

def stageRegion (s : Arm64.State) : Region := ⟨s.sp - 144#64, 48⟩
def savedRegion (s : Arm64.State) : Region := ⟨s.sp - 96#64, 96⟩

theorem stage_slice (s : Arm64.State) : stageRegion s = regionSlice (frameRegion s) 0 48 := by
  simp [stageRegion, regionSlice, frameRegion]
theorem saved_slice (s : Arm64.State) : savedRegion s = regionSlice (frameRegion s) 48 96 := by
  unfold savedRegion regionSlice frameRegion
  congr 1
  bv_decide

theorem Invocation.stageValid {base : Word} (c : Invocation base) : (stageRegion c.cpu).Valid := by
  rw [stage_slice]
  exact regionSlice_valid _ _ _ c.frameValid (show _ ≤ 144 by decide)
theorem Invocation.savedValid {base : Word} (c : Invocation base) : (savedRegion c.cpu).Valid := by
  rw [saved_slice]
  exact regionSlice_valid _ _ _ c.frameValid (show _ ≤ 144 by decide)
theorem Invocation.stageInside {base : Word} (c : Invocation base) (p : Word) (hit : (stageRegion c.cpu).Contains p) :
    (frameRegion c.cpu).Contains p := by
  rw [stage_slice] at hit
  exact regionSlice_inside _ _ _ c.frameValid (show _ ≤ 144 by decide) p hit
theorem Invocation.savedInside {base : Word} (c : Invocation base) (p : Word) (hit : (savedRegion c.cpu).Contains p) :
    (frameRegion c.cpu).Contains p := by
  rw [saved_slice] at hit
  exact regionSlice_inside _ _ _ c.frameValid (show _ ≤ 144 by decide) p hit

theorem Invocation.coordGrants {base : Word} (c : Invocation base) (i : Fin 3) :
    Crypto.BlsG1Neg.ARM64.WordGrants c.cpu.mem (coordinate (c.cpu.readReg64 .x0) i)
      (coordinate (c.cpu.readReg64 .x1) i) 6 := by
  intro j inside
  have width : 8 * j + 8 ≤ 48 := by omega
  exact ⟨caller_region_read _ _ (coordinate_valid c.inputValid i) (fun p h => c.readInput p (coordinate_inside c.inputValid i h)) _ _ width,
    caller_region_write _ _ (coordinate_valid c.outputValid i) (fun p h => c.writeOutput p (coordinate_inside c.outputValid i h)) _ _ width⟩

theorem Invocation.coordDisjoint {base : Word} (c : Invocation base) (i j : Fin 3) :
    (coordinateRegion (c.cpu.readReg64 .x0) i).Disjoint (coordinateRegion (c.cpu.readReg64 .x1) j) :=
  fun p h => c.disjoint p ⟨coordinate_inside c.inputValid i h.1, coordinate_inside c.outputValid j h.2⟩

set_option maxRecDepth 8192 in
theorem Invocation.apart {base : Word} (c : Invocation base) : InputApart c.cpu := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [savedRegion, copyRegion] using c.savedValid
  · intro p both
    apply c.frameInput p
    exact ⟨c.savedInside p (by simpa [savedRegion, copyRegion] using both.2),
      coordinate_inside c.inputValid 1 (by simpa [coordinateRegion, coordinate, copyRegion] using both.1)⟩
  · simpa [coordinateRegion, coordinate, copyRegion] using c.coordDisjoint 1 0
  · simpa [coordinateRegion, coordinate, copyRegion] using c.coordDisjoint 1 2

#print axioms Invocation.apart
end Crypto.BlsG1Neg.ARM64Actual
