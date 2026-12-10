import Proofs.BlsG1Neg.RISCV64ActualRegions
import Proofs.BlsG1Neg.WordOutput

namespace Crypto.BlsG1Neg.RISCV64Actual
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsG1Neg (copyRegion separate_words)
open Crypto.BlsG1Neg.ARM64 (coordinate coordinateRegion coordinate_valid coordinate_inside copied_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.HMACSHA256.ARM64 (frameMem)

set_option maxRecDepth 8192 in
theorem Invocation.input_staged {base : Addr} (c : Invocation base) :
    readWords (prepared c.cpu).mem (frameBase c.cpu) = readWords c.cpu.mem (source c.cpu + 48#64) := by
  have yvalid : (copyRegion (source c.cpu + 48#64) 6).Valid := coordinate_valid c.inputExtent 1
  have xvalid : (copyRegion (destination c.cpu) 6).Valid := by
    simpa [copyRegion, coordinateRegion, coordinate] using coordinate_valid c.outputExtent 0
  have zvalid : (copyRegion (destination c.cpu + 96#64) 6).Valid := coordinate_valid c.outputExtent 2
  have savedvalid : (copyRegion (frameBase c.cpu + 48#64) 13).Valid := by simpa [copyRegion, savedRegion] using c.savedValid
  have apartX : (copyRegion (source c.cpu + 48#64) 6).Disjoint (copyRegion (destination c.cpu) 6) := by
    simpa [copyRegion, coordinateRegion, coordinate] using c.coordinate_disjoint 1 0
  have apartZ : (copyRegion (source c.cpu + 48#64) 6).Disjoint (copyRegion (destination c.cpu + 96#64) 6) :=
    c.coordinate_disjoint 1 2
  have apartSaved : (copyRegion (source c.cpu + 48#64) 6).Disjoint (copyRegion (frameBase c.cpu + 48#64) 13) := by
    intro p both
    apply c.separation p (.inr (.inr (.inr (coordinate_inside c.inputExtent 1 both.1))))
    exact .inr (c.savedInside p (by simpa [copyRegion, savedRegion] using both.2))
  rw [c.memory_prepared]
  unfold writeCoordinate
  rw [copied_words, separate_words _ yvalid zvalid apartZ, separate_words _ yvalid xvalid apartX]
  unfold frameMemory
  exact separate_words _ yvalid savedvalid apartSaved


set_option maxRecDepth 8192 in
theorem Invocation.prepared_preserves {base p : Addr} (c : Invocation base)
    (outsideFrame : ¬(frameRegion c.cpu).Contains p)
    (outsideOutput : ¬(Crypto.BlsG1Neg.ARM64.wholePoint (destination c.cpu)).Contains p) :
    (prepared c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have noStage : ¬(copyRegion (frameBase c.cpu) 6).Contains p :=
    fun h => outsideFrame (c.stageInside p (by simpa [copyRegion, stageRegion] using h))
  have noSaved : ¬(copyRegion (frameBase c.cpu + 48#64) 13).Contains p :=
    fun h => outsideFrame (c.savedInside p (by simpa [copyRegion, savedRegion] using h))
  have noX : ¬(copyRegion (destination c.cpu) 6).Contains p :=
    fun h => outsideOutput (coordinate_inside c.outputExtent 0 (by simpa [copyRegion, coordinateRegion, coordinate] using h))
  have noZ : ¬(copyRegion (destination c.cpu + 96#64) 6).Contains p :=
    fun h => outsideOutput (coordinate_inside c.outputExtent 2 (by simpa [copyRegion, coordinateRegion, coordinate] using h))
  have validX : (copyRegion (destination c.cpu) 6).Valid := by simpa [copyRegion, coordinateRegion, coordinate] using coordinate_valid c.outputExtent 0
  have validZ : (copyRegion (destination c.cpu + 96#64) 6).Valid := coordinate_valid c.outputExtent 2
  have validStage : (copyRegion (frameBase c.cpu) 6).Valid := by simpa [copyRegion, stageRegion] using c.stageValid
  have validSaved : (copyRegion (frameBase c.cpu + 48#64) 13).Valid := by simpa [copyRegion, savedRegion] using c.savedValid
  rw [c.memory_prepared]
  unfold writeCoordinate frameMemory
  rw [Crypto.BlsG1Neg.written_cells_outside _ validStage noStage,
    Crypto.BlsG1Neg.written_cells_outside _ validZ noZ,
    Crypto.BlsG1Neg.written_cells_outside _ validX noX]
  change (Crypto.HMACSHA256.ARM64.writeWords _ _ _ 13).cells p = _
  exact Crypto.BlsG1Neg.written_cells_outside _ validSaved noSaved

theorem Invocation.prepared_shared {base p : Addr} (c : Invocation base)
    (shared : (scope base c.cpu).shared p) : (prepared c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have outside := c.separation p shared
  exact c.prepared_preserves (fun h => outside (.inr h)) (fun h => outside (.inl h))

#print axioms Invocation.prepared_shared
#print axioms Invocation.input_staged
end Crypto.BlsG1Neg.RISCV64Actual
