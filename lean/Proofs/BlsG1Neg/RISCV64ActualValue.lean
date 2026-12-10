import Proofs.BlsG1Neg.RISCV64ActualReturn
import Proofs.BlsG1Neg.EthLibBridge

namespace Crypto.BlsG1Neg.RISCV64Actual
open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpNeg.RISCV64.Standard (memoryWords)
open Crypto.BlsG1Neg (copyRegion separate_words other_coordinate_words fp_words_written)
open Crypto.BlsG1Neg.ARM64 (coordinate coordinateRegion coordinate_valid coordinate_inside pointAt copied_words)

private theorem Invocation.outputStage {base : Addr} (c : Invocation base) (i : Fin 3) :
    (copyRegion (coordinate (destination c.cpu) i) 6).Disjoint (copyRegion (frameBase c.cpu) 6) := by
  intro p both
  exact c.frameDestination p ⟨c.stageInside p (by simpa [copyRegion, stageRegion] using both.2),
    coordinate_inside c.outputExtent i (by simpa [coordinateRegion, copyRegion] using both.1)⟩

private theorem Invocation.inputSaved {base : Addr} (c : Invocation base) (i : Fin 3) :
    (copyRegion (coordinate (source c.cpu) i) 6).Disjoint (copyRegion (frameBase c.cpu + 48#64) 13) := by
  intro p both
  apply c.separation p (.inr (.inr (.inr (coordinate_inside c.inputExtent i (by simpa [coordinateRegion, copyRegion] using both.1)))))
  exact .inr (c.savedInside p (by simpa [savedRegion, copyRegion] using both.2))

attribute [local irreducible] prepared called afterFp
set_option maxRecDepth 8192 in
theorem Invocation.serialValue {base : Addr} (c : Invocation base) :
    Crypto.BlsG1Neg.Result (pointAt c.cpu.mem (source c.cpu)) (pointAt (complete c.cpu).mem (destination c.cpu)) := by
  have c0 (x : Addr) : coordinate x 0 = x := by simp [coordinate]
  have c2 (x : Addr) : coordinate x 2 = x + 96#64 := by rfl
  have inv (i : Fin 3) : (copyRegion (coordinate (source c.cpu) i) 6).Valid := by
    simpa [copyRegion, coordinateRegion] using coordinate_valid c.inputExtent i
  have outv (i : Fin 3) : (copyRegion (coordinate (destination c.cpu) i) 6).Valid := by
    simpa [copyRegion, coordinateRegion] using coordinate_valid c.outputExtent i
  have sv : (copyRegion (frameBase c.cpu + 48#64) 13).Valid := by simpa [copyRegion, savedRegion] using c.savedValid
  have stv : (copyRegion (frameBase c.cpu) 6).Valid := by simpa [copyRegion, stageRegion] using c.stageValid
  apply Crypto.BlsG1Neg.result_of_coordinates
  · unfold pointAt
    simp only
    apply congrArg Words.bytes
    rw [c.finished.2.2.2.2, c.childSerial.1]
    change readWords (Crypto.HMACSHA256.ARM64.writeWords _ _ _ 6) _ = _
    rw [other_coordinate_words _ c.outputExtent (by decide : (0 : Fin 3) ≠ 1), c.memory_prepared]
    unfold writeCoordinate
    rw [separate_words _ (outv 0) stv (c.outputStage 0)]
    have zValid : (copyRegion (destination c.cpu + 96#64) 6).Valid := by simpa [copyRegion, coordinateRegion, coordinate] using coordinate_valid c.outputExtent 2
    have x0 := outv 0
    rw [c0] at x0
    have apart : (copyRegion (destination c.cpu) 6).Disjoint (copyRegion (destination c.cpu + 96#64) 6) := by
      simpa [copyRegion, coordinateRegion, coordinate] using Crypto.BlsG1Neg.ARM64.coordinates_disjoint c.outputExtent (by decide : (0 : Fin 3) ≠ 2)
    rw [c0, separate_words _ x0 zValid apart, copied_words, frameMemory]
    simp only [show Crypto.BlsG1Neg.RISCV64.saved.length = 13 by decide, c0]
    exact separate_words _ (by simpa [c0] using inv 0) sv (by simpa [c0] using c.inputSaved 0)
  · unfold pointAt Crypto.BlsFpNeg.Result
    have y : readWords (complete c.cpu).mem (coordinate (destination c.cpu) 1) =
        Crypto.BlsFpNeg.negateWords (memoryWords c.cpu (coordinate (source c.cpu) 1)) := by
      rw [c.finished.2.2.2.2, c.childSerial.1]
      simpa [Crypto.BlsFpNeg.RISCV64.Standard.Actual.writeResult,
        Crypto.BlsFpNeg.RISCV64.Standard.Actual.nthWord, Crypto.BlsFpNeg.ARM64.nthWord] using
        fp_words_written (prepared c.cpu).mem (coordinate (destination c.cpu) 1)
          (Crypto.BlsFpNeg.negateWords (memoryWords c.cpu (coordinate (source c.cpu) 1)))
    rw [y]
    have bound : (memoryWords c.cpu (coordinate (source c.cpu) 1)).value < Crypto.BlsFpNeg.modulus := by
      rw [← c.ready.input]
      exact c.ready.canonical
    have answer := Crypto.BlsFpNeg.negateWords_reference (memoryWords c.cpu (coordinate (source c.cpu) 1)) bound
    simpa [Crypto.BlsFpNeg.Result] using answer
  · unfold pointAt
    simp only
    apply congrArg Words.bytes
    rw [c.finished.2.2.2.2, c.childSerial.1]
    change readWords (Crypto.HMACSHA256.ARM64.writeWords _ _ _ 6) _ = _
    rw [other_coordinate_words _ c.outputExtent (by decide : (2 : Fin 3) ≠ 1), c.memory_prepared]
    unfold writeCoordinate
    rw [separate_words _ (outv 2) stv (c.outputStage 2), c2, copied_words]
    have in2 := inv 2
    have out0 := outv 0
    have saved := c.inputSaved 2
    rw [c2] at in2 saved
    rw [c0] at out0
    have apart : (copyRegion (source c.cpu + 96#64) 6).Disjoint (copyRegion (destination c.cpu) 6) := by
      simpa [copyRegion, coordinateRegion, coordinate] using c.coordinate_disjoint 2 0
    rw [separate_words _ in2 out0 apart, frameMemory]
    simp only [show Crypto.BlsG1Neg.RISCV64.saved.length = 13 by decide, c2]
    exact separate_words _ in2 sv saved


theorem Invocation.serialFrame {base p : Addr} (c : Invocation base)
    (outside : ¬(scope base c.cpu).exclusive p) : (complete c.cpu).mem.cells p = c.cpu.mem.cells p := by
  have noFrame : ¬(frameRegion c.cpu).Contains p := fun h => outside (.inr h)
  have noOutput : ¬(Crypto.BlsG1Neg.ARM64.wholePoint (destination c.cpu)).Contains p := fun h => outside (.inl h)
  have noY : ¬(copyRegion (coordinate (destination c.cpu) 1) 6).Contains p :=
    fun h => noOutput (coordinate_inside c.outputExtent 1 (by simpa [copyRegion, coordinateRegion] using h))
  rw [c.finished.2.2.2.2, c.childSerial.1]
  change (Crypto.HMACSHA256.ARM64.writeWords _ _ _ 6).cells p = _
  rw [Crypto.BlsG1Neg.written_cells_outside _ (by simpa [copyRegion, coordinateRegion] using coordinate_valid c.outputExtent 1) noY]
  exact c.prepared_preserves noFrame noOutput

theorem Invocation.serialEthLib {base : Addr} (c : Invocation base) :
    let input := pointAt c.cpu.mem (source c.cpu)
    let output := pointAt (complete c.cpu).mem (destination c.cpu)
    (EthLib.Base.ByteOrder.ofLE output.x, EthLib.Base.ByteOrder.ofLE output.y,
      EthLib.Base.ByteOrder.ofLE output.z) =
        Crypto.BlsG1Double.coordinates (EthLib.Cryptography.Bls.G1.neg (Crypto.BlsG1Double.decode input)) := by
  exact Crypto.BlsG1Neg.result_ethlib c.point c.serialValue

#print axioms Invocation.serialFrame
#print axioms Invocation.serialEthLib
#print axioms Invocation.serialValue
end Crypto.BlsG1Neg.RISCV64Actual
