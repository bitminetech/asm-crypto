import Proofs.BlsG1Neg.ARM64ActualRegions
import Proofs.BlsG1Neg.ARM64Prefix

namespace Crypto.BlsG1Neg.ARM64Actual
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsG1Neg.ARM64 (Word coordinate coordinateRegion coordinate_valid coordinate_inside WordGrants grants_written)
open Crypto.HMACSHA256.ARM64 (frameMem writeWords)

set_option maxRecDepth 8192 in
theorem Invocation.prefixGrants {base : Word} (c : Invocation base) : PrefixGrants c.cpu := by
  let s := c.cpu
  have frameWrite : ∀ i : Fin 12, s.mem.canWrite (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    intro i
    apply caller_region_write _ _ c.savedValid (fun p h => c.writeFrame p (c.savedInside p h))
    have := i.isLt
    change 8 * i.val + 8 ≤ 96
    omega
  have cap := capture_effect s c.stackAligned c.frameAligned frameWrite
  have x0 : WordGrants s.mem (s.readReg64 .x0) (s.readReg64 .x1) 6 := by
    simpa [coordinate] using c.coordGrants 0
  have z0 : WordGrants s.mem (s.readReg64 .x0 + 96#64) (s.readReg64 .x1 + 96#64) 6 := by
    simpa [coordinate] using c.coordGrants 2
  have y0 : WordGrants s.mem (s.readReg64 .x0 + 48#64) (s.sp - 144#64) 6 := by
    intro i hi
    have bound : 8 * i + 8 ≤ 48 := by omega
    constructor
    · apply caller_region_read _ _ (coordinate_valid c.inputValid 1)
        (fun p h => c.readInput p (coordinate_inside c.inputValid 1 h))
      simpa [coordinateRegion, coordinate] using bound
    · exact caller_region_write _ _ c.stageValid (fun p h => c.writeFrame p (c.stageInside p h)) _ _ bound
  have capX : WordGrants (captured s).mem (s.readReg64 .x0) (s.readReg64 .x1) 6 := by
    rw [cap.memory, frameMem]
    exact grants_written _ _ _ x0 _
  have ix : (Crypto.BlsG1Neg.ARM64.copyRegion (s.readReg64 .x0) 3).Valid := by simpa [coordinateRegion, coordinate, Crypto.BlsG1Neg.ARM64.copyRegion] using coordinate_valid c.inputValid 0
  have ox : (Crypto.BlsG1Neg.ARM64.copyRegion (s.readReg64 .x1) 3).Valid := by simpa [coordinateRegion, coordinate, Crypto.BlsG1Neg.ARM64.copyRegion] using coordinate_valid c.outputValid 0
  have iz : (Crypto.BlsG1Neg.ARM64.copyRegion (s.readReg64 .x0 + 96#64) 3).Valid := by simpa [coordinateRegion, coordinate, Crypto.BlsG1Neg.ARM64.copyRegion] using coordinate_valid c.inputValid 2
  have oz : (Crypto.BlsG1Neg.ARM64.copyRegion (s.readReg64 .x1 + 96#64) 3).Valid := by simpa [coordinateRegion, coordinate, Crypto.BlsG1Neg.ARM64.copyRegion] using coordinate_valid c.outputValid 2
  have iy : (Crypto.BlsG1Neg.ARM64.copyRegion (s.readReg64 .x0 + 48#64) 3).Valid := by simpa [coordinateRegion, coordinate, Crypto.BlsG1Neg.ARM64.copyRegion] using coordinate_valid c.inputValid 1
  have sy : (Crypto.BlsG1Neg.ARM64.copyRegion (s.sp - 144#64) 3).Valid := by simpa [stageRegion, Crypto.BlsG1Neg.ARM64.copyRegion] using c.stageValid
  have dx : (Crypto.BlsG1Neg.ARM64.copyRegion (s.readReg64 .x0) 3).Disjoint (Crypto.BlsG1Neg.ARM64.copyRegion (s.readReg64 .x1) 3) := by simpa [coordinateRegion, coordinate, Crypto.BlsG1Neg.ARM64.copyRegion] using c.coordDisjoint 0 0
  have dz : (Crypto.BlsG1Neg.ARM64.copyRegion (s.readReg64 .x0 + 96#64) 3).Disjoint (Crypto.BlsG1Neg.ARM64.copyRegion (s.readReg64 .x1 + 96#64) 3) := by simpa [coordinateRegion, coordinate, Crypto.BlsG1Neg.ARM64.copyRegion] using c.coordDisjoint 2 2
  have dy : (Crypto.BlsG1Neg.ARM64.copyRegion (s.readReg64 .x0 + 48#64) 3).Disjoint (Crypto.BlsG1Neg.ARM64.copyRegion (s.sp - 144#64) 3) := by
    intro p both
    exact c.frameInput p ⟨c.stageInside p (by simpa [stageRegion, Crypto.BlsG1Neg.ARM64.copyRegion] using both.2),
      coordinate_inside c.inputValid 1 (by simpa [coordinateRegion, coordinate, Crypto.BlsG1Neg.ARM64.copyRegion] using both.1)⟩
  have x := Crypto.BlsG1Neg.ARM64.copy_coordinate (captured s) 0 (by simpa [cap.src] using ix)
    (by simpa [cap.dst] using ox) (by simpa [cap.src, cap.dst] using dx)
    (by simpa [cap.src, cap.dst] using capX)
  have firstMemory : (firstCopy s).mem = writeWords (captured s).mem (s.readReg64 .x1)
      (fun i => (captured s).mem.read64 (s.readReg64 .x0 + BitVec.ofNat 64 (8 * i))) 6 := by
    simpa [cap.src, cap.dst] using x.1
  have zgrant : WordGrants (firstCopy s).mem (s.readReg64 .x0 + 96#64) (s.readReg64 .x1 + 96#64) 6 := by
    rw [firstMemory, cap.memory, frameMem]
    exact grants_written _ _ _ (grants_written _ _ _ z0 _) _
  have xsrc : (firstCopy s).readReg64 .x19 = s.readReg64 .x0 := x.2.2.2.2.1.trans cap.src
  have xdst : (firstCopy s).readReg64 .x20 = s.readReg64 .x1 := x.2.2.2.2.2.trans cap.dst
  have z := Crypto.BlsG1Neg.ARM64.copy_coordinate (firstCopy s) 96 (by simpa [xsrc] using iz)
    (by simpa [xdst] using oz) (by simpa [xsrc, xdst] using dz) (by simpa [xsrc, xdst] using zgrant)
  have secondMemory : (secondCopy s).mem = writeWords (firstCopy s).mem (s.readReg64 .x1 + 96#64)
      (fun i => (firstCopy s).mem.read64 (s.readReg64 .x0 + 96#64 + BitVec.ofNat 64 (8 * i))) 6 := by
    simpa [xsrc, xdst] using z.1
  have ygrant : WordGrants (secondCopy s).mem (s.readReg64 .x0 + 48#64) (s.sp - 144#64) 6 := by
    rw [secondMemory, firstMemory, cap.memory, frameMem]
    exact grants_written _ _ _ (grants_written _ _ _ (grants_written _ _ _ y0 _) _) _
  exact ⟨c.stackAligned, c.frameAligned, frameWrite, ix, ox, iz, oz, iy, sy, dx, dz, dy, capX, zgrant, ygrant⟩

#print axioms Invocation.prefixGrants
end Crypto.BlsG1Neg.ARM64Actual
