import Proofs.BlsG1Neg.ARM64ActualFinish
import Proofs.BlsG1Neg.ARM64Result
import Proofs.BlsG1Neg.EthLibBridge

namespace Crypto.BlsG1Neg.ARM64Actual
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Neg (copyRegion separate_words other_coordinate_words fp_words_written)
open Crypto.BlsG1Neg.ARM64 (Word coordinate coordinateRegion coordinate_valid coordinate_inside pointAt copied_words)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister)
attribute [local irreducible] prepared staged called afterFp

private theorem Invocation.outputStage {base : Word} (c : Invocation base) (i : Fin 3) :
    (copyRegion (coordinate (c.cpu.readReg64 .x1) i) 6).Disjoint (copyRegion (c.cpu.sp - 144#64) 6) := by
  intro addr both
  exact c.frameOutput addr ⟨c.stageInside addr (by simpa [stageRegion, copyRegion] using both.2),
    coordinate_inside c.outputValid i (by simpa [coordinateRegion, copyRegion] using both.1)⟩

private theorem Invocation.inputSaved {base : Word} (c : Invocation base) (i : Fin 3) :
    (copyRegion (coordinate (c.cpu.readReg64 .x0) i) 6).Disjoint (copyRegion (c.cpu.sp - 96#64) 12) := by
  intro addr both
  exact c.frameInput addr ⟨c.savedInside addr (by simpa [savedRegion, copyRegion] using both.2),
    coordinate_inside c.inputValid i (by simpa [coordinateRegion, copyRegion] using both.1)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 200000 in
theorem Invocation.serialValue {base : Word} (c : Invocation base) :
    Crypto.BlsG1Neg.Result (pointAt c.cpu.mem (c.cpu.readReg64 .x0))
      (pointAt (complete c.cpu).mem (c.cpu.readReg64 .x1)) := by
  have c0 (x : Word) : coordinate x 0 = x := by simp [coordinate]
  have c2 (x : Word) : coordinate x 2 = x + 96#64 := by rfl
  have p := prefix_effect c.cpu c.prefixGrants
  have cap := capture_effect c.cpu c.stackAligned c.frameAligned c.prefixGrants.frameWrite
  have inv (i : Fin 3) : (copyRegion (coordinate (c.cpu.readReg64 .x0) i) 6).Valid := by
    simpa [copyRegion, coordinateRegion] using coordinate_valid c.inputValid i
  have outv (i : Fin 3) : (copyRegion (coordinate (c.cpu.readReg64 .x1) i) 6).Valid := by
    simpa [copyRegion, coordinateRegion] using coordinate_valid c.outputValid i
  have sv : (copyRegion (c.cpu.sp - 96#64) 12).Valid := by simpa [copyRegion, savedRegion] using c.savedValid
  have stv : (copyRegion (c.cpu.sp - 144#64) 6).Valid := by simpa [copyRegion, stageRegion] using c.stageValid
  apply Crypto.BlsG1Neg.result_of_coordinates
  · unfold pointAt
    simp only
    apply congrArg Words.bytes
    rw [c.finished.2.2.2.2.1, c.childSerial.1]
    change readWords (Crypto.HMACSHA256.ARM64.writeWords _ _ _ 6) _ = _
    rw [show c.cpu.readReg64 .x1 + 48#64 = coordinate (c.cpu.readReg64 .x1) 1 by rfl,
      other_coordinate_words _ c.outputValid (by decide : (0 : Fin 3) ≠ 1), p.stageMemory,
      separate_words _ (outv 0) stv (c.outputStage 0), p.secondMemory,
      show c.cpu.readReg64 .x1 + 96#64 = coordinate (c.cpu.readReg64 .x1) 2 by rfl,
      other_coordinate_words _ c.outputValid (by decide : (0 : Fin 3) ≠ 2), p.firstMemory]
    rw [c0, c0]
    rw [copied_words, cap.memory, frameMem]
    exact separate_words _ (by simpa [coordinate] using inv 0) sv (by simpa [coordinate] using c.inputSaved 0)
  · unfold pointAt Crypto.BlsFpNeg.Result
    have y : readWords (complete c.cpu).mem (coordinate (c.cpu.readReg64 .x1) 1) =
        Crypto.BlsFpNeg.negateWords (readWords c.cpu.mem (c.cpu.readReg64 .x0 + 48#64)) := by
      rw [c.finished.2.2.2.2.1, c.childSerial.1]
      simpa [Crypto.BlsFpNeg.ARM64.Standard.Actual.writeWords, coordinate,
        Crypto.BlsFpNeg.ARM64.Standard.Actual.nthWord, Crypto.BlsFpNeg.ARM64.nthWord] using
        fp_words_written (staged c.cpu).mem (c.cpu.readReg64 .x1 + 48#64)
          (Crypto.BlsFpNeg.negateWords (readWords c.cpu.mem (c.cpu.readReg64 .x0 + 48#64)))
    rw [y]
    have answer := Crypto.BlsFpNeg.negateWords_reference (readWords c.cpu.mem (c.cpu.readReg64 .x0 + 48#64)) c.canonicalY
    simpa [Crypto.BlsFpNeg.Result, coordinate] using answer
  · unfold pointAt
    simp only
    apply congrArg Words.bytes
    rw [c.finished.2.2.2.2.1, c.childSerial.1]
    change readWords (Crypto.HMACSHA256.ARM64.writeWords _ _ _ 6) _ = _
    rw [show c.cpu.readReg64 .x1 + 48#64 = coordinate (c.cpu.readReg64 .x1) 1 by rfl,
      other_coordinate_words _ c.outputValid (by decide : (2 : Fin 3) ≠ 1), p.stageMemory,
      separate_words _ (outv 2) stv (c.outputStage 2), p.secondMemory]
    rw [c2, c2]
    have separate := c.coordDisjoint 2 0
    have in2 := inv 2
    have out0 := outv 0
    have saved := c.inputSaved 2
    rw [c2] at in2 saved
    rw [c0] at out0
    have apart : (copyRegion (c.cpu.readReg64 .x0 + 96#64) 6).Disjoint
        (copyRegion (c.cpu.readReg64 .x1) 6) := by
      simpa [copyRegion, coordinateRegion, c0, c2] using separate
    rw [copied_words, p.firstMemory, separate_words _ in2 out0 apart,
      cap.memory, frameMem, separate_words _ in2 sv saved]



theorem Invocation.serialFrame {base : Word} (c : Invocation base) (address : Word)
    (outside : ¬(scope base c.cpu).exclusive address) :
    (complete c.cpu).mem.cells address = c.cpu.mem.cells address := by
  have noFrame : ¬(frameRegion c.cpu).Contains address := fun h => outside (.inr h)
  have noOutput : ¬(Crypto.BlsG1Neg.ARM64.wholePoint (c.cpu.readReg64 .x1)).Contains address := fun h => outside (.inl h)
  have noY : ¬(coordinateRegion (c.cpu.readReg64 .x1) 1).Contains address :=
    fun h => noOutput (coordinate_inside c.outputValid 1 h)
  rw [c.finished.2.2.2.2.1, c.childSerial.1]
  change (Crypto.HMACSHA256.ARM64.writeWords _ _ _ 6).cells address = _
  rw [Crypto.HMACSHA256.ARM64.writeWords_outside _ _ _ _ _
    (by simpa [coordinateRegion, coordinate] using caller_outside_delta _ (coordinate_valid c.outputValid 1) address noY)]
  have p := prefix_effect c.cpu c.prefixGrants
  rw [← p.memory]
  exact c.prefixFrame address noFrame noOutput

#print axioms Invocation.serialFrame
theorem Invocation.serialEthLib {base : Word} (c : Invocation base) :
    let input := pointAt c.cpu.mem (c.cpu.readReg64 .x0)
    let output := pointAt (complete c.cpu).mem (c.cpu.readReg64 .x1)
    (EthLib.Base.ByteOrder.ofLE output.x, EthLib.Base.ByteOrder.ofLE output.y,
      EthLib.Base.ByteOrder.ofLE output.z) =
        Crypto.BlsG1Double.coordinates (EthLib.Cryptography.Bls.G1.neg (Crypto.BlsG1Double.decode input)) := by
  exact Crypto.BlsG1Neg.result_ethlib c.inputPoint c.serialValue

#print axioms Invocation.serialEthLib
#print axioms Invocation.serialValue
end Crypto.BlsG1Neg.ARM64Actual
